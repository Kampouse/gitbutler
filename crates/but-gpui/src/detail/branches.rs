//! The Branches page: branches outside the workspace, newest first, local ones and the ones
//! only a remote has alike, each with what it would bring in, ready to apply or delete. Beside
//! the list, an overview of the work under way until one is opened, then its diff.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use bstr::ByteSlice as _;
use gpui::{
    AnyElement, App, Bounds, ClickEvent, Context, Div, MouseButton, MouseDownEvent, Pixels, Point,
    SharedString, Stateful, WeakEntity, Window, actions, div, prelude::*,
};

mod overview;

actions!(
    branches,
    [
        ApplyBranch,
        NewWorktreeFromBranch,
        EditDescription,
        ShowOnlyLocalBranches,
    ]
);

use super::panes::{
    Crumb, CrumbTo, GROUP_GAP, SIDE_INSET, list_empty, list_filtered_out, measured, meta_item,
    meta_row, page_title, pinned_label, reveal_side_row, rows_under, side_filters, side_list,
    step_from, title_text, with_pinned_label,
};
use super::{Detail, PageFold};

use crate::app::AppView;
use crate::app::{CopyBranchName, CopyCommitId, OpenPullRequest};
use crate::backend::branches::{self, ApplyOutcome, DescribeBranch, OtherBranch};
use crate::backend::upstream::{self, ACTIVITY_DAYS, TargetCommit};
use crate::backend::{
    self, ChangeKind, Checkout, CommitId, DiffBody, DiffLine, DiffSource, FileDiff, FullName,
    ReviewState,
};
use crate::clipboard;
use crate::edits::{BRANCH_ALIASES, CherryPick, Discard};
use crate::overlays::{MenuItem, has_keys};
use crate::state::{BranchStatus, Label, Overlay, Picks, ProjectId, ProjectTab, Selection, Store};
use crate::theme::Theme;
use crate::transfer::Moving;
use crate::ui::Text;
use crate::ui::illustration::Illustration;
use crate::ui::person::{author_avatar, byline, byline_avatar};
use crate::ui::text_input::TextInput;
use crate::ui::{
    CommitPlace, Fold, Icon, PullRequestState, Tooltip, branch_item, button, chain_guides,
    commit_item, dp, error_summary, field_leading, filter_input, filter_menu, group_label, h_flex,
    icon_button, list_sticky_header, loading_state, plural, review, shown_row, small_icon,
    stack_caption, tag, v_flex,
};
use crate::ui::{MetaPartTone, meta_part};

/// One branch's review on the Reviews page: the comments pinned at its tip, which the
/// agent reads as its checklist or in place of a fresh read.
#[derive(Debug, Clone)]
pub(super) struct ReviewGroup {
    /// The branch's short name, for the group's header.
    pub branch: String,
    pub ref_name: FullName,
    /// Where the notes were read, so Submit and Start send what's shown.
    pub tip: String,
    /// How many commits it has that its target doesn't, for the diff it shows: the
    /// branch's whole contribution, fork point to tip.
    pub ahead: Option<usize>,
    pub comments: Vec<crate::backend::ReviewComment>,
}

/// An agent pass this app sent: the branch, the tip it started from, and once the
/// branch's tip has moved on, what the pass changed. The Reviews page shows it as
/// one honest line — running, then what landed — instead of leaving Jean to infer
/// the loop from cards.
pub(super) struct AgentPass {
    pub project: ProjectId,
    pub ref_name: String,
    pub started_tip: String,
    pub landed: Option<crate::backend::PassSummary>,
}

/// Where a comment card sits: its group and its place in the note, and the id that
/// keys its elements. A resolve's place the detail pane looks up itself.
struct CardSpot<'a> {
    group: &'a ReviewGroup,
    ix: usize,
    id: usize,
}

/// A branch's read-only diff: the tip it was read at, then the files.
pub(super) type BranchDiff = (String, std::sync::Arc<Vec<crate::backend::FileDiff>>);

/// The Reviews page's branch diffs, by project, then branch.
pub(super) type ReviewDiffs = HashMap<ProjectId, HashMap<String, BranchDiff>>;

/// Where cards stood at the page's paints: the note's identity, then the paint that
/// measured it and the content position it found.
pub(super) type CardPositions = HashMap<(String, usize, i64), (u64, f32)>;

pub(super) struct Branches {
    project: ProjectId,
    /// The project's branches when the list loaded; a reload that changes none of them
    /// leaves the list as it is.
    seen: u64,
    list: Vec<OtherBranch>,
    /// The workspace's applied branches, which the list leaves to the navigator and the
    /// overview counts too.
    applied: Vec<OtherBranch>,
    /// The selected branch, by ref, whose diff shows; none while the overview does.
    selected: Option<FullName>,
    /// The selection is the caption of `selected`'s stack, which names its top branch: that
    /// one's changes are the whole stack's.
    stack: bool,
    /// The branches whose commits show under them, by ref: folded until opened, as the
    /// navigator's are.
    open: HashSet<FullName>,
    /// The stacks whose branches are folded away under their caption, by their top branch.
    folded: HashSet<FullName>,
    /// Open branches' commits, by ref and what they were loaded for.
    commits: HashMap<FullName, (Loaded, Vec<TargetCommit>)>,
    /// One of the selected branch's commits, to see on its own and to copy into the workspace.
    commit: Option<CommitId>,
    /// Commits of the selected branch picked along with the selected one (⌘- or ⇧-click), to
    /// cherry-pick together.
    picked: Picks<CommitId>,
    /// The one person whose branches are listed, by name, as `OtherBranch::people` has it.
    who: Option<String>,
    /// How recently the branches the list keeps changed.
    recency: Recency,
    /// The overview lists everyone who wrote them, not only those who wrote the most.
    people_open: bool,
    /// Why reading the branches failed, shown in place of the list.
    failed: Option<String>,
}

impl Branches {
    fn branch(&self, ref_name: &FullName) -> Option<&OtherBranch> {
        self.list.iter().find(|b| b.ref_name == *ref_name)
    }

    pub(in crate::detail) fn selected_branch(&self) -> Option<&OtherBranch> {
        self.branch(self.selected.as_ref()?)
    }

    /// The commits listed under branch `ref_name`: its own, not those of the branches below it
    /// in a stack.
    fn listed_commits(&self, ref_name: &FullName) -> &[TargetCommit] {
        let own = self.branch(ref_name).and_then(|b| b.own_commits);
        match self.commits.get(ref_name) {
            Some((_, commits)) => own.and_then(|own| commits.get(..own)).unwrap_or(commits),
            None => &[],
        }
    }

    /// What cherry-picking commit `id` takes, each by its title: the picks, in the order
    /// they're listed, when it's one of them, or else just it.
    fn cherry_picks(&self, id: CommitId) -> Arc<[(CommitId, SharedString)]> {
        // Not merges, as `git cherry-pick` refuses them too: which side to take isn't said.
        let copy = |commit: &TargetCommit| {
            (!commit.merge).then(|| (commit.id, commit.title.clone().into()))
        };
        let Some(ref_name) = self.selected.as_ref().filter(|_| self.picked.contains(&id)) else {
            let mut listed = self.commits.values().flat_map(|(_, commits)| commits);
            return listed
                .find(|commit| commit.id == id)
                .and_then(copy)
                .into_iter()
                .collect();
        };
        (self.listed_commits(ref_name).iter())
            .filter(|commit| self.picked.contains(&commit.id))
            .filter_map(copy)
            .collect()
    }

    /// `all` of `project`'s branches as read when its workspace was `seen`, the applied ones
    /// apart, keeping what of `previous` still applies: the branch opened, those open and
    /// their commits, and the filters.
    fn read(
        project: ProjectId,
        seen: u64,
        all: Vec<OtherBranch>,
        previous: Option<Branches>,
    ) -> Self {
        let (applied, list): (Vec<_>, Vec<_>) = all.into_iter().partition(|b| b.applied);
        // The branch opened, while it's listed: once it goes, as an agent renamed or
        // deleted it, the overview shows rather than another branch in its place.
        let selected = (previous.as_ref())
            .and_then(|b| b.selected.clone())
            .filter(|ref_name| list.iter().any(|b| b.ref_name == *ref_name));
        // Which branches were open and their commits, of those still listed, and the
        // selected commit while its branch stays selected.
        let listed = |ref_name: &FullName| list.iter().any(|b| b.ref_name == *ref_name);
        let (who, recency, people_open) = (previous.as_ref())
            .map(|b| (b.who.clone(), b.recency, b.people_open))
            .unwrap_or_default();
        let (open, folded, commits, commit, picked, stack) = match previous {
            Some(b) => {
                let same = b.selected == selected;
                (
                    b.open.into_iter().filter(|r| listed(r)).collect(),
                    b.folded.into_iter().filter(|r| listed(r)).collect(),
                    b.commits.into_iter().filter(|(r, _)| listed(r)).collect(),
                    b.commit.filter(|_| same),
                    if same { b.picked } else { Picks::default() },
                    b.stack && same,
                )
            }
            None => Default::default(),
        };
        Branches {
            project,
            seen,
            list,
            applied,
            selected,
            stack,
            open,
            folded,
            commits,
            commit,
            picked,
            who,
            recency,
            people_open,
            failed: None,
        }
    }
}

/// A branch's tip and how many commits it has that the target doesn't: a fetch can land
/// some of its commits on the target without moving its tip.
type Loaded = (CommitId, Option<usize>);

/// How many people the filter menu offers, the most active first.
const PEOPLE_IN_MENU: usize = 10;

/// The list's filters, besides the text: whose branches, by their pull request, and how
/// recently changed; one left out counts what each of its choices would show.
#[derive(Clone, Copy, PartialEq)]
enum Facet {
    Who,
    Status,
    Recency,
    /// Counts what the brief filter would show, whether it's on or not.
    Brief,
}

/// How recently a branch has to have changed for the list to keep it.
#[derive(Clone, Copy, Default, PartialEq)]
enum Recency {
    #[default]
    Any,
    Today,
    Week,
    Month,
}

impl Recency {
    const ALL: [Recency; 4] = [Recency::Any, Recency::Today, Recency::Week, Recency::Month];

    fn label(self) -> &'static str {
        match self {
            Recency::Any => "Any time",
            Recency::Today => "Today",
            Recency::Week => "Last 7 days",
            Recency::Month => "Last 30 days",
        }
    }

    /// How many days back it reaches, today the first; for any time, the last 30, which is
    /// as far back as the overview and the People card count.
    fn days(self) -> i64 {
        match self {
            Recency::Today => 1,
            Recency::Week => 7,
            Recency::Any | Recency::Month => ACTIVITY_DAYS as i64,
        }
    }

    /// The first day it reaches back to, as `upstream::day_of` numbers them.
    fn since(self, today: i64) -> i64 {
        today - (self.days() - 1)
    }

    /// Whether something last changed at `time`, if that's known, is recent enough; one
    /// after `today` counts as today's.
    fn keeps(self, time: Option<i64>, today: i64) -> bool {
        self == Recency::Any
            || time.is_some_and(|time| upstream::day_of(time).min(today) >= self.since(today))
    }
}

/// The pull request choices, as the filter menu and the chip name them. There's no Merged
/// choice: the page is for work under way, and the project's page lists what merged.
const STATUSES: [(BranchStatus, &str); 6] = [
    (BranchStatus::NotMerged, "In progress"),
    (BranchStatus::Open, "Open"),
    (BranchStatus::Draft, "Draft"),
    (BranchStatus::Closed, "Closed"),
    (BranchStatus::NoPullRequest, "No pull request"),
    (BranchStatus::Any, "Any"),
];

/// A row of the list: a heading over the branches last changed on a day, as the project's
/// history heads its commits; a stack's caption, by its top branch's index, with how many of its
/// branches show and whether they're folded away; a branch by index into the list; or a
/// commit of an open one, by the branch's index and its own. A branch in a stack shown with
/// others, and its commits, sit a step in (`stacked`).
enum Row {
    /// A day's label, and whether a day goes before it, so a gap goes over it.
    Heading(String, bool),
    Stack(usize, usize, bool),
    Branch(usize, bool),
    Commit(usize, usize, bool),
}

impl Detail {
    /// List `project`'s branches, the applied ones apart; unless `force`, only when its
    /// workspace changed.
    pub(super) fn load_branches(
        &mut self,
        project: &ProjectId,
        force: bool,
        cx: &mut Context<Self>,
    ) {
        let Some(path) = self.store.read(cx).path(project) else {
            return;
        };
        // What the listing depends on: the project's branches, as its last full load saw them.
        let seen = (self.store.read(cx).workspace(project)).map_or(0, |ws| ws.refs);
        if !force && self.branches_for(project).is_some_and(|b| b.seen == seen) {
            return;
        }
        let project = project.clone();
        self._branches_load = cx.spawn(async move |this, cx| {
            let result = backend::run(move || branches::all_branches(&path)).await;
            this.update(cx, |this, cx| {
                // When read for the project page's count, that page stays as it is.
                let shown = [ProjectTab::Branches, ProjectTab::Reviews]
                    .iter()
                    .any(|tab| this.on_tab(*tab).as_ref() == Some(&project));
                let mut all = match result {
                    Ok(all) => all,
                    // Said in place of the list, which comes back as it was once a read on a
                    // later change works.
                    Err(err) => {
                        tracing::warn!(?err, "couldn't list the branches");
                        let key = project.clone();
                        let empty = || Branches::read(project, seen, Vec::new(), None);
                        let branches = this.branches.entry(key).or_insert_with(empty);
                        branches.failed = Some(format!("{err:#}"));
                        if shown {
                            this.refresh_diff(false, cx);
                        }
                        return cx.notify();
                    }
                };
                // One a linked worktree the navigator shows has checked out is in use there,
                // as applied ones are in the workspace.
                if let Some(ws) = this.store.read(cx).workspace(&project) {
                    for b in all.iter_mut().filter(|b| b.local) {
                        b.applied |= ws.checked_out_in(&b.ref_name).is_some();
                    }
                }
                let previous = this.branches.remove(&project);
                let branches = Branches::read(project.clone(), seen, all, previous);
                this.branches.insert(project.clone(), branches);
                // The Reviews page reads the notes over the fresh list.
                if this.project_tab() == ProjectTab::Reviews && shown {
                    this.load_reviews(&project, cx);
                }
                // One asked for from another page, before the listing landed, is the one
                // selected as it arrives.
                if let Some((_owner, ref_name)) =
                    this.wanted.clone().filter(|(owner, _)| owner == &project)
                {
                    if let Some(branches) = this.branches.get_mut(&project) {
                        branches.selected = Some(ref_name);
                        branches.stack = false;
                        branches.commit = None;
                        branches.picked.clear();
                    }
                    this.hide_files(true, false, cx);
                    this.wanted = None;
                }
                // With nothing else in mind, a list that just landed selects the branch that's
                // checked out, which a plain-git checkout's workspace doesn't name.
                if let Some(branches) = this.branches.get_mut(&project)
                    && branches.selected.is_none()
                    && let Some(path) = this.store.read(cx).path(&project)
                    && let Some(head) = backend::checked_out_branch(&path)
                    && branches.list.iter().any(|b| b.ref_name == head)
                {
                    branches.selected = Some(head);
                }
                this.load_open_commits(&project, cx);
                if shown {
                    this.open_waiting(true, cx);
                    // The filter may hide what's selected now.
                    this.select_shown_branch(cx);
                    this.refresh_diff(false, cx);
                    // The opened branch may have moved, and the list landing doesn't notify the store.
                    this.ask_briefs(cx);
                }
                cx.notify();
            })
            .ok();
        });
    }

    /// How many of `project`'s branches aren't applied, as its Branches page lists them at
    /// first: with commits of their own, and no merged or closed pull request.
    pub(super) fn unapplied(&self, project: &ProjectId) -> Option<usize> {
        let branches = self.branches_for(project)?;
        Some(
            (branches.list.iter())
                .filter(|b| b.own_commits != Some(0))
                .filter(|b| status_keeps(BranchStatus::NotMerged, b))
                .count(),
        )
    }

    pub(in crate::detail) fn branches_for(&self, project: &ProjectId) -> Option<&Branches> {
        self.branches.get(project).filter(|b| b.failed.is_none())
    }

    /// Whether a commit of the Branches page's branch is what's picked, rather than all of it.
    pub(super) fn branch_commit_picked(&self) -> bool {
        (self.page_branches()).is_some_and(|branches| branches.commit.is_some())
    }

    fn page_branches(&self) -> Option<&Branches> {
        match self.on_tab(ProjectTab::Branches) {
            Some(project) => self.branches_for(&project),
            _ => None,
        }
    }

    fn page_branches_mut(&mut self) -> Option<&mut Branches> {
        match self.on_tab(ProjectTab::Branches) {
            Some(project) => self
                .branches
                .get_mut(&project)
                .filter(|b| b.failed.is_none()),
            _ => None,
        }
    }

    /// The branch whose diff shows; none while the overview does.
    pub(crate) fn selected_other_branch(&self, project: &ProjectId) -> Option<&OtherBranch> {
        self.branches_for(project)?.selected_branch()
    }

    /// Whether the keys are on a branch's own row of the Branches page's list.
    fn on_branch_row(&self, project: &ProjectId, window: &Window) -> bool {
        self.side_list_focused(window)
            && (self.branches_for(project))
                .is_some_and(|branches| branches.commit.is_none() && !branches.stack)
    }

    fn opened_branch(&self, project: &ProjectId) -> Option<FullName> {
        Some(self.selected_other_branch(project)?.ref_name.clone())
    }

    /// How many commits Cherry-pick takes from the Branches page, with those picked with the
    /// selected one.
    pub(crate) fn branch_cherry_picks(&self) -> Option<usize> {
        let branches = self.page_branches()?;
        Some(branches.cherry_picks(branches.commit?).len())
    }

    /// Whether the Branches page shows its overview beside the list, with no branch opened.
    pub(crate) fn showing_branches_overview(&self) -> bool {
        match self.on_tab(ProjectTab::Branches) {
            Some(project) => self
                .branches_for(&project)
                .is_none_or(|b| b.selected.is_none()),
            _ => false,
        }
    }

    /// Esc on the Branches page with a branch opened: back to the overview, whether it did. The
    /// app, which Esc is handled in, redraws for the diff that goes.
    pub fn close_opened_branch(&mut self, cx: &mut Context<Self>) -> bool {
        let opened = (self.on_tab(ProjectTab::Branches))
            .is_some_and(|project| self.selected_other_branch(&project).is_some());
        if opened {
            self.select_other_branch(None, cx);
        }
        opened
    }

    /// The commit picked of the opened branch, which shows its message over the tabs.
    pub(super) fn picked_branch_commit(&self, project: &ProjectId) -> Option<&TargetCommit> {
        let branch = self.selected_other_branch(project)?;
        let branches = self.branches_for(project)?;
        let id = branches.commit?;
        let (_, commits) = branches.commits.get(&branch.ref_name)?;
        commits.iter().find(|c| c.id == id)
    }

    /// Branch `ref_name` of `project`'s list, while it's still listed: what a menu opened on
    /// it acts on, even once a reload has selected another.
    pub(super) fn listed_branch(
        &self,
        project: &ProjectId,
        ref_name: &FullName,
    ) -> Option<&OtherBranch> {
        self.branches_for(project)?.branch(ref_name)
    }

    /// None while the overview shows.
    pub(super) fn branches_source(&self, project: &ProjectId) -> Option<DiffSource> {
        let branch = self.selected_other_branch(project)?;
        if let Some(id) = self.selected_branch_commit(project) {
            return Some(DiffSource::Commit(id));
        }
        Some(DiffSource::Branch {
            tip: branch.tip,
            ahead: branch.ahead,
        })
    }

    fn selected_branch_commit(&self, project: &ProjectId) -> Option<CommitId> {
        self.branches_for(project)?.commit
    }

    /// Load `project`'s open branches' commits that aren't loaded for them as they are now. A
    /// selected commit its branch no longer has is let go.
    fn load_open_commits(&mut self, project: &ProjectId, cx: &mut Context<Self>) {
        // The comments pinned to this branch's tip, refreshed as the branch lands.
        self.load_comments(project, cx);
        let Some(branches) = self.branches_for(project) else {
            return;
        };
        let wanted: Vec<(FullName, Loaded)> = (branches.list.iter())
            .filter(|b| branches.open.contains(&b.ref_name))
            .map(|b| (b.ref_name.clone(), (b.tip, b.ahead)))
            .filter(|(r, key)| (branches.commits.get(r)).is_none_or(|(loaded, _)| loaded != key))
            .collect();
        let Some(path) = (self.store.read(cx).path(project)).filter(|_| !wanted.is_empty()) else {
            return;
        };
        let project = project.clone();
        self._branch_commits_load = cx.spawn(async move |this, cx| {
            let loaded = backend::run(move || {
                Ok(wanted
                    .into_iter()
                    .map(|(r, key)| {
                        let commits = branches::branch_commits(&path, &r);
                        (r, key, commits)
                    })
                    .collect::<Vec<_>>())
            })
            .await;
            this.update(cx, |this, cx| {
                let (Ok(loaded), Some(branches)) = (loaded, this.branches.get_mut(&project)) else {
                    return;
                };
                for (r, key, commits) in loaded {
                    // Unless the branch moved meanwhile. One that failed shows none rather than
                    // loading for good, and is read again once it moves.
                    let current =
                        (branches.list.iter()).any(|b| b.ref_name == r && (b.tip, b.ahead) == key);
                    let commits = commits.unwrap_or_else(|err| {
                        tracing::warn!("couldn't list the branch's commits: {err:#}");
                        Vec::new()
                    });
                    if current {
                        branches.commits.insert(r, (key, commits));
                    }
                }
                let gone = (branches.commit.zip(branches.selected.as_ref()))
                    .and_then(|(id, r)| Some((id, &branches.commits.get(r)?.1)))
                    .is_some_and(|(id, commits)| commits.iter().all(|c| c.id != id));
                if gone {
                    branches.commit = None;
                    branches.picked.clear();
                    this.refresh_diff(true, cx);
                }
                cx.notify();
            })
            .ok();
        });
    }

    /// Fold a stack's branches away under its caption, or show them again, by its top branch.
    /// Folding it over its selected branch or commit selects the caption.
    fn toggle_stack(&mut self, top: &FullName, cx: &mut Context<Self>) {
        let Some(branches) = self.page_branches_mut() else {
            return;
        };
        if branches.folded.remove(top) {
            self.page_folds
                .start(PageFold::Stack(top.to_owned()), true, cx);
            return cx.notify();
        }
        branches.folded.insert(top.to_owned());
        let stack = branches.branch(top).map(|b| b.stack);
        let inside = (branches.selected_branch()).is_some_and(|b| Some(b.stack) == stack);
        let on_caption = branches.stack;
        self.page_folds
            .start(PageFold::Stack(top.to_owned()), false, cx);
        if inside && !on_caption {
            self.select_stack(top.to_owned(), cx);
        }
        cx.notify();
    }

    /// Show a branch's commits under it, or fold them away, as a navigator branch does.
    /// Folding it over its selected commit selects the branch.
    fn toggle_branch(&mut self, ref_name: &FullName, cx: &mut Context<Self>) {
        let Some(branches) = self.page_branches_mut() else {
            return;
        };
        let open = branches.open.insert(ref_name.to_owned());
        if open {
            let project = branches.project.clone();
            self.load_open_commits(&project, cx);
        } else {
            branches.open.remove(ref_name);
            if branches.selected.as_ref() == Some(ref_name) && branches.commit.take().is_some() {
                branches.picked.clear();
                self.show_picked(cx);
            }
        }
        self.page_folds
            .start(PageFold::Branch(ref_name.to_owned()), open, cx);
        cx.notify();
    }

    /// The branches the filters keep, newest first, under headings by when they last
    /// changed, a stack's branches together under a caption while more than one of them shows.
    /// What's folding stays till it's shut.
    fn branch_rows(&self, branches: &Branches, cx: &Context<Self>) -> Vec<Row> {
        let shown: Vec<(usize, &OtherBranch)> = (self.kept_in(branches, &branches.list, None, cx))
            .into_iter()
            .filter_map(|ix| Some((ix, branches.list.get(ix)?)))
            .collect();
        // A stack goes by its newest branch, as the listing orders them.
        let mut newest: HashMap<usize, i64> = HashMap::new();
        for branch in &branches.list {
            if let Some(time) = branch.time {
                let at = newest.entry(branch.stack).or_insert(time);
                *at = (*at).max(time);
            }
        }
        let mut rows = Vec::new();
        let mut group: Option<String> = None;
        for stack in shown.chunk_by(|(_, a), (_, b)| a.stack == b.stack) {
            let Some(&(first_ix, first)) = stack.first() else {
                continue;
            };
            // By the day its newest commit landed, as the project's history heads its commits;
            // one never read goes last.
            let heading = match newest.get(&first.stack) {
                Some(time) => crate::ui::day_label((*time).min(crate::ui::now())),
                None => "Older".to_owned(),
            };
            if group.as_ref() != Some(&heading) {
                rows.push(Row::Heading(heading.clone(), group.is_some()));
                group = Some(heading);
            }
            let stacked = stack.len() > 1;
            if stacked {
                let (top, top_branch) = (branches.list.iter().enumerate())
                    .find(|(_, b)| b.stack == first.stack)
                    .unwrap_or((first_ix, first));
                let folded = branches.folded.contains(&top_branch.ref_name);
                rows.push(Row::Stack(top, stack.len(), folded));
                let closing = self
                    .page_folds
                    .closing(&PageFold::Stack(top_branch.ref_name.clone()));
                if folded && !closing {
                    continue;
                }
            }
            for &(ix, branch) in stack {
                rows.push(Row::Branch(ix, stacked));
                // By its tip only, so the rows stay while a fetch has them reload. Only its
                // own commits: a stacked branch's listing goes on through the ones below it.
                let closing = self
                    .page_folds
                    .closing(&PageFold::Branch(branch.ref_name.clone()));
                if (branches.open.contains(&branch.ref_name) || closing)
                    && let Some(((tip, _), commits)) = branches.commits.get(&branch.ref_name)
                    && *tip == branch.tip
                {
                    let own = branch
                        .own_commits
                        .unwrap_or(commits.len())
                        .min(commits.len());
                    rows.extend((0..own).map(|commit| Row::Commit(ix, commit, stacked)));
                }
            }
        }
        rows
    }

    /// Those of `list`, the list's or the applied ones, the filters keep, by index into it and
    /// folded away or not. All but `skip`'s, which is left out to count its choices.
    fn kept_in(
        &self,
        branches: &Branches,
        list: &[OtherBranch],
        skip: Option<Facet>,
        cx: &App,
    ) -> Vec<usize> {
        let query = self.branch_filter.read(cx).text().trim().to_lowercase();
        let store = self.store.read(cx);
        let prefs = &store.prefs;
        let today = upstream::day_of(crate::ui::now());
        let says = |text: &str| text.to_lowercase().contains(&query);
        let keeps = |branch: &OtherBranch| {
            let named = !query.is_empty() && says(&branch.name);
            let found = query.is_empty()
                || named
                || says(&title(branch))
                || branch.description.as_deref().is_some_and(says)
                || branch.people.iter().any(|person| says(person));
            // Merged and all, as what was explained is worth reading after it's landed too.
            let with_brief = skip == Some(Facet::Brief)
                || self.branches_with_brief.as_ref() == Some(&branches.project);
            let has_brief = (store.brief_at(&branches.project, &branch.name))
                .is_some_and(|known| known.found.is_some());
            // One being deleted leaves at once, and one with no commits of its own shows only
            // when its name is searched for.
            !store.hides_branch(&branches.project, &branch.ref_name)
                && (!with_brief || has_brief)
                && (with_brief || branch.own_commits != Some(0) || named)
                && (branch.local || !prefs.branches_local_only)
                && found
                && (with_brief
                    || skip == Some(Facet::Status)
                    || status_keeps(prefs.branches_status, branch))
                && (skip == Some(Facet::Who)
                    || (branches.who.as_ref()).is_none_or(|who| branch.people.contains(who)))
                && (skip == Some(Facet::Recency) || branches.recency.keeps(branch.time, today))
        };
        (list.iter().enumerate())
            .filter(|(_, branch)| keeps(branch))
            .map(|(ix, _)| ix)
            .collect()
    }

    /// The people at work lately: who wrote commits in the last activity picked, or the last
    /// 30 days, on the branches the filters keep but the person, applied ones too; most
    /// branches first, with how many and an email for their picture. Not everyone who ever
    /// made one, which would put those long gone first and leave out the newly arrived.
    /// Picking someone lists the branches they have any commit of, applied ones aside, so
    /// that list can be longer or shorter than their count.
    fn branch_people(&self, branches: &Branches, cx: &App) -> Vec<(String, String, usize)> {
        let since = branches.recency.since(upstream::day_of(crate::ui::now()));
        let mut people: Vec<(String, String, usize)> = Vec::new();
        // The applied ones too, as the overview counts them.
        let listed = self.kept_in(branches, &branches.list, Some(Facet::Who), cx);
        let applied = self.kept_in(branches, &branches.applied, Some(Facet::Who), cx);
        let listed = listed.into_iter().filter_map(|ix| branches.list.get(ix));
        let applied = applied
            .into_iter()
            .filter_map(|ix| branches.applied.get(ix));
        let kept = listed.chain(applied);
        for branch in kept {
            // Who wrote its commits in those days, each once, not everyone on a branch only
            // rebased then.
            let mut theirs: Vec<usize> = (branch.commits.iter())
                .filter(|commit| commit.day >= since)
                .map(|commit| commit.person)
                .collect();
            theirs.sort_unstable();
            theirs.dedup();
            for person in theirs.into_iter().filter_map(|p| branch.people.get(p)) {
                match people.iter_mut().find(|(name, ..)| name == person) {
                    Some((.., n)) => *n += 1,
                    None => people.push((person.clone(), String::new(), 1)),
                }
            }
        }
        // The one picked stays, with none, when the other filters leave them nothing.
        if let Some(who) = branches
            .who
            .as_ref()
            .filter(|who| !people.iter().any(|p| p.0 == **who))
        {
            people.push((who.clone(), String::new(), 0));
        }
        for (name, email, _) in &mut people {
            *email = email_of(branches, name);
        }
        people.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| a.0.cmp(&b.0)));
        people
    }

    /// How many branches the filters keep but the pull request one, for each choice of it.
    fn status_counts(&self, branches: &Branches, cx: &App) -> Vec<(BranchStatus, usize)> {
        let kept = self.kept_in(branches, &branches.list, Some(Facet::Status), cx);
        (STATUSES.iter())
            .map(|(status, _)| {
                let n = (kept.iter())
                    .filter_map(|ix| branches.list.get(*ix))
                    .filter(|branch| status_keeps(*status, branch))
                    .count();
                (*status, n)
            })
            .collect()
    }

    /// List only `who`'s branches, or everyone's.
    pub(crate) fn filter_person(&mut self, who: Option<String>, cx: &mut Context<Self>) {
        if let Some(branches) = self.page_branches_mut() {
            branches.who = who;
        }
        self.select_shown_branch(cx);
        cx.notify();
    }

    /// List the branches by their pull request, as `status` picks.
    pub(crate) fn filter_status(&mut self, status: BranchStatus, cx: &mut Context<Self>) {
        (self.store).update(cx, |store, cx| {
            store.set_prefs(|prefs| prefs.branches_status = status, cx)
        });
        self.select_shown_branch(cx);
        cx.notify();
    }

    fn filter_recency(&mut self, recency: Recency, cx: &mut Context<Self>) {
        if let Some(branches) = self.page_branches_mut() {
            branches.recency = recency;
        }
        self.select_shown_branch(cx);
        cx.notify();
    }

    /// Let go of the opened branch once the filters hide it, so the overview shows rather
    /// than the diff of one the list doesn't.
    pub(crate) fn select_shown_branch(&mut self, cx: &mut Context<Self>) {
        let Some(branches) = self.page_branches() else {
            return;
        };
        // A caption stays while it's listed, though the filter hides its top branch.
        let rows = self.branch_rows(branches, cx);
        if branches.stack && rows.iter().any(|row| is_selected(branches, row)) {
            return;
        }
        // One folded away in its stack still counts.
        let selected = |ix: &usize| {
            (branches.list.get(*ix))
                .is_some_and(|b| Some(&b.ref_name) == branches.selected.as_ref())
        };
        if (self.kept_in(branches, &branches.list, None, cx).iter()).any(selected) {
            // A stack the filter leaves one branch of has no caption to stay on.
            if branches.stack {
                self.select_other_branch(branches.selected.clone(), cx);
            }
        } else if branches.selected.is_some() {
            self.select_other_branch(None, cx);
        }
    }

    pub(super) fn select_other_branch(
        &mut self,
        ref_name: Option<FullName>,
        cx: &mut Context<Self>,
    ) {
        self.select_listed(ref_name, false, cx)
    }

    /// On the branches page, select `ref_name` — where a link from another page lands, as a
    /// merge review's "what it brought" does. Before the listing has landed, it's remembered,
    /// and selected as it arrives.
    pub(super) fn focus_branch(&mut self, ref_name: FullName, cx: &mut Context<Self>) {
        let Some(project) = self.on_tab(ProjectTab::Branches) else {
            return;
        };
        self.wanted = Some((project.clone(), ref_name.clone()));
        if let Some(branches) = self.page_branches_mut() {
            branches.selected = Some(ref_name);
            branches.stack = false;
            branches.commit = None;
            branches.picked.clear();
            self.load_open_commits(&project, cx);
            self.show_picked(cx);
        }
        // The branch's files, which a list page keeps hidden beside its list at first: what
        // the link came here for.
        self.hide_files(true, false, cx);
    }

    /// Select the caption of the stack whose top branch is `top`.
    fn select_stack(&mut self, top: FullName, cx: &mut Context<Self>) {
        self.select_listed(Some(top), true, cx)
    }

    fn select_listed(&mut self, ref_name: Option<FullName>, stack: bool, cx: &mut Context<Self>) {
        self.close_message();
        if let Some(branches) = self.page_branches_mut() {
            branches.selected = ref_name;
            branches.stack = stack;
            branches.commit = None;
            branches.picked.clear();
            let project = branches.project.clone();
            self.load_open_commits(&project, cx);
        }
        self.show_picked(cx);
    }

    /// Select commit `id` of the branch `ref_name`, which it's listed under, alone.
    fn select_branch_commit(&mut self, ref_name: &FullName, id: CommitId, cx: &mut Context<Self>) {
        self.close_message();
        if let Some(branches) = self.page_branches_mut() {
            branches.selected = Some(ref_name.to_owned());
            branches.stack = false;
            branches.commit = Some(id);
            branches.picked.clear();
        }
        self.show_picked(cx);
    }

    /// ⌘-click picks commit `id` along with the selected one, or drops it; ⇧-click (`run`)
    /// picks the commits between them, as the navigator does. On another branch than the
    /// selected commit's, it selects just it.
    fn pick_branch_commit(
        &mut self,
        ref_name: &FullName,
        id: CommitId,
        run: bool,
        cx: &mut Context<Self>,
    ) {
        let Some(branches) = self.page_branches_mut() else {
            return;
        };
        let Some(at) = branches
            .commit
            .filter(|_| branches.selected.as_ref() == Some(ref_name))
        else {
            return self.select_branch_commit(ref_name, id, cx);
        };
        let next = match run {
            true => {
                let order: Vec<CommitId> = (branches.listed_commits(ref_name).iter())
                    .map(|c| c.id)
                    .collect();
                branches.picked.run(&order, &at, &id)
            }
            false => Some(branches.picked.toggle(&at, &id)),
        };
        if let Some(next) = next {
            branches.commit = Some(next);
        }
        self.show_picked(cx);
    }

    /// ↓ or ↑ (`delta`) in the list: the next or previous stack, branch or commit shown, kept
    /// in view. Says whether there was one.
    pub(super) fn step_branches(&mut self, delta: isize, cx: &mut Context<Self>) -> bool {
        let Some(branches) = self.page_branches() else {
            return false;
        };
        let rows = self.branch_rows(branches, cx);
        // Over the headings, which aren't selected.
        let selectable: Vec<(usize, &Row)> = (rows.iter().enumerate())
            .filter(|(_, row)| !matches!(row, Row::Heading(..)))
            .collect();
        // A selected branch folded away in its stack steps from the stack's row.
        let in_stack = |top: usize| {
            let stack = branches.list.get(top).map(|b| b.stack);
            (branches.selected_branch()).is_some_and(|b| Some(b.stack) == stack)
        };
        let at = selectable.iter().position(|&(_, row)| {
            is_selected(branches, row) || matches!(*row, Row::Stack(top, _, true) if in_stack(top))
        });
        let Some(&(next, row)) = step_from(&selectable, at, delta) else {
            return false;
        };
        let count = rows.len();
        self.select_branch_row(row, cx);
        reveal_side_row(&self.branches_scroll, count, next, false, Theme::get(cx));
        true
    }

    /// ⇧→ in the list: open the selected stack or branch, or step into it when it's open.
    /// ⇧← folds it, or steps from one of its commits or branches back up to it.
    fn fold_branches(&mut self, open: bool, cx: &mut Context<Self>) {
        let Some(branches) = self.page_branches() else {
            return;
        };
        let Some(branch) = branches.selected_branch() else {
            return;
        };
        let ref_name = branch.ref_name.clone();
        if branches.stack {
            let folded = branches.folded.contains(&ref_name);
            return match (open, folded) {
                (true, true) | (false, false) => self.toggle_stack(&ref_name, cx),
                (true, false) => {
                    self.step_branches(1, cx);
                }
                (false, true) => {}
            };
        }
        let is_open = branches.open.contains(&ref_name);
        match (open, branches.commit.is_some(), is_open) {
            (true, false, false) if branch.own_commits != Some(0) => {
                self.toggle_branch(&ref_name, cx)
            }
            (true, false, true) => {
                self.step_branches(1, cx);
            }
            (false, true, _) => self.select_other_branch(Some(ref_name), cx),
            (false, false, true) => self.toggle_branch(&ref_name, cx),
            // A branch in a stack shown with others goes up to its caption.
            (false, false, false) => {
                let rows = self.branch_rows(branches, cx);
                let at = rows.iter().position(|row| is_selected(branches, row));
                let in_stack = |at: &usize| matches!(rows.get(*at), Some(Row::Branch(_, true)));
                let caption = at.filter(in_stack).and_then(|at| {
                    rows.iter().take(at).rev().find_map(|row| match row {
                        Row::Stack(top, ..) => branches.list.get(*top).map(|b| b.ref_name.clone()),
                        _ => None,
                    })
                });
                if let Some(top) = caption {
                    self.select_stack(top, cx);
                }
            }
            _ => {}
        }
    }

    /// Return in the TUI's keymap: fold or unfold the selected stack, or the selected
    /// branch's commits. One of its commits stays as it is.
    fn toggle_branches_fold(&mut self, cx: &mut Context<Self>) {
        let Some(branches) = self.page_branches() else {
            return;
        };
        let Some(branch) = branches.selected_branch() else {
            return;
        };
        let ref_name = branch.ref_name.clone();
        if branches.stack {
            self.toggle_stack(&ref_name, cx)
        } else if branches.commit.is_none()
            && (branches.open.contains(&ref_name) || branch.own_commits != Some(0))
        {
            self.toggle_branch(&ref_name, cx)
        }
    }

    fn select_branch_row(&mut self, row: &Row, cx: &mut Context<Self>) {
        let Some(branches) = self.page_branches() else {
            return;
        };
        let (Row::Stack(ix, ..) | Row::Branch(ix, _) | Row::Commit(ix, ..)) = *row else {
            return;
        };
        let Some(ref_name) = branches.list.get(ix).map(|b| b.ref_name.clone()) else {
            return;
        };
        match *row {
            Row::Heading(..) => {}
            Row::Stack(..) => self.select_stack(ref_name, cx),
            Row::Branch(..) => self.select_other_branch(Some(ref_name), cx),
            Row::Commit(_, commit, _) => {
                let Some((_, commits)) = branches.commits.get(&ref_name) else {
                    return;
                };
                let Some(id) = commits.get(commit).map(|c| c.id) else {
                    return;
                };
                self.select_branch_commit(&ref_name, id, cx)
            }
        }
    }

    /// Offer what a branch's header does, and its pull request and name.
    fn branch_menu(
        &mut self,
        project: &ProjectId,
        ref_name: &FullName,
        at: Point<Pixels>,
        cx: &mut Context<Self>,
    ) {
        let (project, ref_name) = (project.clone(), ref_name.to_owned());
        self.open_menu(
            at,
            move |this, cx| this.branch_menu_items(&project, &ref_name, cx),
            cx,
        );
    }

    /// The tip of `ref_name`, how many review comments are pinned to it, and how many of
    /// them are still open, as the menu names. `None` where the repo is unknown, and for
    /// a tip nothing is pinned to, and when everything pinned is done.
    fn review_at_tip(
        &self,
        project: &ProjectId,
        ref_name: &FullName,
        cx: &Context<Self>,
    ) -> Option<(String, usize, usize)> {
        let branch = self.listed_branch(project, ref_name)?;
        let path = self.store.read(cx).path(project)?;
        let tip = branch.tip.0.to_string();
        let notes = backend::review_notes(&path, &tip);
        let open = notes.iter().filter(|note| !note.resolved).count();
        (!notes.is_empty() && open > 0).then_some((tip, notes.len(), open))
    }

    /// Hand the pinned review to Hermes, which starts the pass and reports to Jean's chat.
    fn submit_review(
        &mut self,
        project: &ProjectId,
        ref_name: &FullName,
        tip: String,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let Some(path) = self.store.read(cx).path(project) else {
            return;
        };
        let branch = ref_name.to_string();
        let notes = backend::review_notes(&path, &tip);
        let (count, open) = (
            notes.len(),
            notes.iter().filter(|note| !note.resolved).count(),
        );
        let sent_note = format!("Review of {ref_name} sent to Hermes");
        let _hermes = cx.spawn(async move |this, cx| {
            let sent = backend::run(move || {
                backend::hermes_submit(&path, &branch, &tip, count, open, "review_submit")
            })
            .await;
            this.update(cx, |this, cx| {
                let note = match sent {
                    Ok(()) => sent_note,
                    Err(err) => format!("Hermes didn't take the review: {err}"),
                };
                this.store.update(cx, |store, cx| store.snack(note, cx));
            })
            .ok();
        });
        self._hermes_load = _hermes;
    }

    /// The command's way in: the branch named, wherever the selection says it is.
    pub(crate) fn start_agent_review_selected(
        &mut self,
        project: &ProjectId,
        ref_name: &FullName,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let Some(branch) = self.listed_branch(project, ref_name) else {
            return;
        };
        let tip = branch.tip.0.to_string();
        self.start_agent_review(project, ref_name, tip, window, cx);
    }

    /// Read every branch's pinned comments for the Reviews page, in the background,
    /// then show what carries any. A branch whose tip moved has its read-only diff
    /// let go, and the filtered branch's is read again.
    pub(super) fn load_reviews(&mut self, project: &ProjectId, cx: &mut Context<Self>) {
        let Some(path) = self.store.read(cx).path(project) else {
            return;
        };
        let Some(branches) = self.branches_for(project) else {
            return;
        };
        let list: Vec<(String, FullName, String, Option<usize>)> = (branches.list.iter())
            .map(|branch| {
                (
                    branch.name.clone(),
                    branch.ref_name.clone(),
                    branch.tip.0.to_string(),
                    branch.ahead,
                )
            })
            .collect();
        // Where each branch stood at the last look: a tip that has moved on takes its
        // open comments along, or the page reads the new tip and finds nothing there.
        let previous: std::collections::HashMap<String, String> = self
            .reviews_tips
            .get(project)
            .into_iter()
            .flatten()
            .map(|(branch, tip)| (branch.clone(), tip.clone()))
            .collect();
        let project = project.clone();
        // While the page is on, watch the repository's heads directly: a pass's
        // commits (or Jean's own) move a ref without touching the app, and the
        // usual load path never re-runs — the branch cache holds — so a cheap
        // poll is the only honest way the banner lands and the carry rides.
        self.start_reviews_poll(&project, cx);
        // The pass this app last sent, if it is still waiting to land: when the
        // branch's tip has moved past the one it started from, the page says what
        // the pass changed instead of leaving Jean to infer it from cards.
        let watch = self
            .agent_pass
            .as_ref()
            .filter(|pass| pass.landed.is_none())
            .map(|pass| (pass.ref_name.clone(), pass.started_tip.clone()));
        let tips_now: Vec<(String, String)> = (list.iter())
            .map(|(name, _, tip, _)| (name.clone(), tip.clone()))
            .collect();
        let watch_path = path.clone();

        self._reviews_load = cx.spawn(async move |this, cx| {
            let landed = crate::backend::run(move || {
                Ok(watch.and_then(|(watched, started_tip)| {
                    // The pass stores the branch's full ref name; the list speaks
                    // short names — compare on the branch's own last segment.
                    let watched_short = watched.rsplit('/').next().unwrap_or(&watched);
                    tips_now
                        .iter()
                        .find(|(name, tip)| {
                            *name == watched_short && tip.as_str() != started_tip.as_str()
                        })
                        .and_then(|(_, tip)| {
                            crate::backend::pass_summary(&watch_path, &started_tip, tip).ok()
                        })
                }))
            })
            .await
            .unwrap_or(None);

            let groups = crate::backend::run(move || {
                Ok(list
                    .into_iter()
                    .filter_map(|(name, ref_name, tip, ahead)| {
                        if let Some(previous) = previous.get(&name).filter(|at| at.as_str() != tip)
                            && let Err(err) =
                                crate::backend::carry_review_notes(&path, previous, &tip)
                        {
                            tracing::warn!(%err, "couldn't carry the branch's comments");
                        }
                        let comments = crate::backend::review_notes(&path, &tip);
                        if comments.is_empty() {
                            None
                        } else {
                            Some(ReviewGroup {
                                branch: name,
                                ref_name,
                                tip,
                                ahead,
                                comments,
                            })
                        }
                    })
                    .collect::<Vec<_>>())
            })
            .await;
            let groups = groups.unwrap_or_else(|err| {
                tracing::warn!(%err, "couldn't read the branches' reviews");
                Vec::new()
            });
            this.update(cx, move |this, cx| {
                this.reviews.insert(project.clone(), groups);
                // The watched pass landed: stamp what it changed, and the page's
                // banner turns from "running" into the record of what the agent did.
                if landed.is_some()
                    && let Some(pass) = this.agent_pass.as_mut()
                {
                    pass.landed = landed;
                }
                // Remember where each branch stands now: the next load compares
                // against this map and carries whatever moved.
                this.reviews_tips.insert(
                    project.clone(),
                    (this.reviews.get(&project).into_iter().flatten())
                        .map(|group| (group.branch.clone(), group.tip.clone()))
                        .collect(),
                );
                // A diff read at a tip the branch has left is a diff of a branch that
                // no longer is.
                let tips: std::collections::HashMap<&str, &str> = this
                    .reviews
                    .get(&project)
                    .into_iter()
                    .flatten()
                    .map(|group| (group.branch.as_str(), group.tip.as_str()))
                    .collect();
                if let Some(by_branch) = this.reviews_diffs.get_mut(&project) {
                    by_branch.retain(|branch, (tip, _)| {
                        tips.get(branch.as_str())
                            .is_some_and(|now| *now == tip.as_str())
                    });
                }
                if this.reviews_filter.is_some() {
                    this.load_reviews_diff(&project, None, cx);
                }
                cx.notify();
            })
            .ok();
        });
    }

    /// While the Reviews page is on, watch the repository's heads every few
    /// seconds: when one moved past what the page last loaded, load again so the
    /// pass's banner lands and the open comments carry. Each load supersedes the
    /// previous loop by generation; a loop wakes once, finds itself old or the
    /// page gone, and exits.
    fn start_reviews_poll(&mut self, project: &ProjectId, cx: &mut Context<Self>) {
        self.reviews_poll_gen += 1;
        let mine = self.reviews_poll_gen;
        let project = project.clone();
        cx.spawn(async move |this, cx| {
            loop {
                cx.background_executor()
                    .timer(std::time::Duration::from_secs(5))
                    .await;
                let Some(this) = this.upgrade() else {
                    break;
                };
                let Some(path) = this.update(cx, |this, cx| {
                    if this.reviews_poll_gen != mine
                        || this.project_tab() != ProjectTab::Reviews
                        || this.on_tab(ProjectTab::Reviews).as_ref() != Some(&project)
                    {
                        return None;
                    }
                    this.store.read(cx).path(&project)
                }) else {
                    break;
                };
                let watch_path = path.clone();
                let tips = match crate::backend::run(move || crate::backend::head_tips(&path)).await
                {
                    Ok(tips) => tips,
                    Err(_) => continue,
                };
                let moved = this.update(cx, |this, _| {
                    let changed = this.reviews_heads.get(&project).is_none_or(|baseline| {
                        baseline.len() != tips.len()
                            || tips
                                .iter()
                                .any(|(name, tip)| baseline.get(name) != Some(tip))
                    });
                    this.reviews_heads.insert(project.clone(), tips.clone());
                    changed
                });

                if moved {
                    this.update(cx, |this, cx| this.load_branches(&project, true, cx));
                }
                // The pass this app sent may have landed on a branch the page's
                // list never shows (an applied one, say): the poll reads the
                // repository's heads directly, so it says what the pass did even
                // where the list can't.
                let watch = this.update(cx, |this, _| {
                    this.agent_pass
                        .as_ref()
                        .filter(|pass| pass.landed.is_none())
                        .map(|pass| {
                            (
                                pass.project.clone(),
                                pass.ref_name.clone(),
                                pass.started_tip.clone(),
                            )
                        })
                });
                if let Some((pass_project, ref_name, started_tip)) = watch
                    && let Some(tip) = ref_name
                        .rsplit('/')
                        .next()
                        .filter(|short| tips.get(*short).is_some_and(|tip| tip != &started_tip))
                        .and_then(|short| tips.get(short).cloned())
                {
                    let summary = crate::backend::run(move || {
                        crate::backend::pass_summary(&watch_path, &started_tip, &tip)
                    })
                    .await
                    .ok();

                    this.update(cx, move |this, _| {
                        if let Some(summary) = summary
                            && let Some(pass) = this.agent_pass.as_mut()
                            && pass.project == pass_project
                            && pass.landed.is_none()
                        {
                            pass.landed = Some(summary);
                        }
                    });
                }
            }
        })
        .detach();
    }

    /// The agent pass this app sent: while it runs one line of waiting, then the
    /// record of what it changed — so the loop is readable in the app, not just
    /// inferred from cards going quiet. It shows even where the page has no
    /// groups to place beside it.
    fn agent_pass_line(&self, project: &ProjectId, theme: &Theme) -> Option<AnyElement> {
        let pass = self
            .agent_pass
            .as_ref()
            .filter(|pass| pass.project == *project)?;
        let branch = pass.ref_name.rsplit('/').next().unwrap_or(&pass.ref_name);
        let text = match &pass.landed {
            Some(summary) if summary.commits > 0 => format!(
                "Agent pass landed on {branch} · {} commits · {} files · +{} −{}",
                summary.commits, summary.files, summary.insertions, summary.deletions
            ),
            Some(_) => {
                format!("Agent pass landed on {branch} · no commits — reviewed in place")
            }
            None => format!("Agent pass running on {branch}…"),
        };
        Some(
            h_flex()
                .px_2()
                .py_1p5()
                .border_b_1()
                .border_color(theme.border)
                .child(
                    div()
                        .text_12()
                        .text_color(theme.subtle_foreground)
                        .child(text),
                )
                .into_any_element(),
        )
    }

    /// Read a branch's diff for the Reviews page, in the background: its whole
    /// contribution, fork point to tip, that the page shows read-only with the comments
    /// pinned at their lines. `None` reads the page's filtered branch; the detail pane
    /// passes the branch whose issue is open. A branch that has moved on is read again.
    fn load_reviews_diff(
        &mut self,
        project: &ProjectId,
        branch: Option<&str>,
        cx: &mut Context<Self>,
    ) {
        let Some(filter) = branch
            .map(str::to_string)
            .or_else(|| self.reviews_filter.clone())
        else {
            return;
        };
        let project = project.clone();
        let Some(path) = self.store.read(cx).path(&project) else {
            return;
        };
        let Some(group) = self
            .reviews
            .get(&project)
            .and_then(|groups| groups.iter().find(|group| group.branch == filter))
        else {
            return;
        };
        let tip = group.tip.clone();
        let ahead = group.ahead;
        if self
            .reviews_diffs
            .get(&project)
            .and_then(|by_branch| by_branch.get(&filter))
            .is_some_and(|(read_at, _)| *read_at == tip)
        {
            return;
        }
        let key = (project.clone(), filter.clone());
        if self.reviews_diff_inflight.as_ref() == Some(&key) {
            return;
        }
        self.reviews_diff_inflight = Some(key);
        let branch = filter.clone();
        let tip_at = tip.clone();
        self._reviews_diff_load = cx.spawn(async move |this, cx| {
            let files = crate::backend::run(move || -> anyhow::Result<Vec<FileDiff>> {
                let oid = gix::ObjectId::from_hex(tip.as_bytes())?;
                backend::load_diff(
                    &path,
                    DiffSource::Branch {
                        tip: CommitId(oid),
                        ahead,
                    },
                    None,
                    None,
                    Some(3),
                    Some(4),
                )
            })
            .await;
            this.update(cx, move |this, cx| {
                this.reviews_diff_inflight = None;
                let files = files.unwrap_or_else(|err| {
                    tracing::warn!(%err, "couldn't read the branch's diff");
                    Vec::new()
                });
                this.reviews_diffs
                    .entry(project.clone())
                    .or_default()
                    .insert(branch, (tip_at, std::sync::Arc::new(files)));
                cx.notify();
            })
            .ok();
        });
    }

    /// The Reviews page: a group per branch that carries comments, its cards under its
    /// header, and the sends right there — the agent is one poke away, per branch.
    fn render_reviews_page(
        &self,
        project: &ProjectId,
        branches: &Branches,
        theme: &Theme,
        cx: &Context<Self>,
    ) -> AnyElement {
        let Some(groups) = self.reviews.get(project) else {
            // The branches are in; the notes are still being read.
            return loading_state("Reading the branches' reviews…", theme, cx);
        };
        let project = project.clone();
        let mut col = v_flex().size_full().track_focus(&self.side_focus);
        if groups.is_empty() {
            let unreviewed = branches.list.len();
            if let Some(banner) = self.agent_pass_line(&project, theme) {
                col = col.child(banner);
            }
            return col
                .child(list_empty(
                    Illustration::Papers,
                    "No reviews yet".to_owned(),
                    format!(
                        "Comment on a branch's files, then Submit review to Hermes. \
                         {unreviewed} branches carry none."
                    ),
                    theme,
                    cx,
                ))
                .into_any_element();
        }
        let mut col = col;
        // The page's paint count moves: cards measure themselves into this paint, and
        // the stepper reads the last paint that completed.
        self.reviews_gen.set(self.reviews_gen.get() + 1);
        // One list of everything said, newest first, each card tagged with its branch.
        let flat: Vec<(usize, usize, &crate::backend::ReviewComment, &ReviewGroup)> = groups
            .iter()
            .enumerate()
            .flat_map(|(group_ix, group)| {
                group
                    .comments
                    .iter()
                    .enumerate()
                    .map(move |(ix, comment)| (group_ix, ix, comment, group))
            })
            .collect();
        let mut flat = flat;
        flat.sort_by_key(|(_, _, note, _)| std::cmp::Reverse(note.at));

        let open_total = flat.iter().filter(|(_, _, note, _)| !note.resolved).count();
        let resolved_total = flat.len() - open_total;
        let chips = h_flex().flex_wrap().items_center().gap_1().px_2().py_1p5();
        let chips = chips.child(
            button("reviews-chip-all", format!("All · {open_total} open"))
                .small()
                .selected(self.reviews_filter.is_none())
                .on_click(cx.listener(|this, _, _, cx| {
                    this.reviews_filter = None;
                    this.reviews_expanded = None;
                    cx.notify();
                })),
        );
        let chips = groups
            .iter()
            .enumerate()
            .fold(chips, |chips, (group_ix, group)| {
                let open = group.comments.iter().filter(|note| !note.resolved).count();
                let active = self.reviews_filter.as_deref() == Some(group.branch.as_str());
                chips.child(
                    button(
                        ("reviews-chip", group_ix),
                        format!("{} · {open}", group.branch),
                    )
                    .small()
                    .selected(active)
                    .on_click(cx.listener({
                        let name = group.branch.clone();
                        let project = project.clone();
                        move |this, _, _, cx| {
                            this.reviews_filter =
                                if this.reviews_filter.as_deref() == Some(name.as_str()) {
                                    None
                                } else {
                                    Some(name.clone())
                                };
                            this.reviews_expanded = None;
                            this.load_reviews_diff(&project, None, cx);
                            cx.notify();
                        }
                    })),
                )
            });
        let chips = chips.child(
            button("reviews-chip-resolved", format!("✓ {resolved_total}"))
                .small()
                .selected(self.reviews_show_resolved)
                .on_click(cx.listener(|this, _, _, cx| {
                    this.reviews_show_resolved = !this.reviews_show_resolved;
                    cx.notify();
                })),
        );
        // The agent pass this app sent: while it runs one line of waiting, then the
        // record of what it changed — so the loop is readable in the app, not just
        // inferred from cards going quiet.
        if let Some(banner) = self.agent_pass_line(&project, theme) {
            col = col.child(banner);
        }
        col = col.child(chips);
        // The issues the page carries: the branch's visible comments, or every card
        // the timeline shows.
        let issues = match self
            .reviews_filter
            .as_ref()
            .and_then(|filter| groups.iter().find(|group| group.branch == *filter))
        {
            Some(group) => group
                .comments
                .iter()
                .filter(|note| !note.resolved || self.reviews_show_resolved)
                .count(),
            _ => flat
                .iter()
                .filter(|(_, _, note, _)| !note.resolved || self.reviews_show_resolved)
                .count(),
        };
        col = col.child(self.reviews_stepper(issues, theme, cx));

        // The filtered branch's actions: the whole review starts and leaves from here.
        if let Some(group) = self
            .reviews_filter
            .as_ref()
            .and_then(|filter| groups.iter().find(|group| group.branch == *filter))
        {
            let (ref_name, tip) = (group.ref_name.clone(), group.tip.clone());
            let (ref_name_sub, tip_sub) = (ref_name.clone(), tip.clone());
            let (ref_name_fix, tip_fix) = (ref_name.clone(), tip.clone());
            let branch_name = group.branch.clone();
            col = col.child(
                h_flex()
                    .items_center()
                    .gap_2()
                    .px_2()
                    .py_1p5()
                    .child(
                        button("start-agent-review-toolbar", "Start agent review")
                            .icon(Icon::Ai)
                            .small()
                            .on_click(cx.listener({
                                let project = project.clone();
                                move |this, _, window, cx| {
                                    this.start_agent_review(
                                        &project,
                                        &ref_name,
                                        tip.clone(),
                                        window,
                                        cx,
                                    )
                                }
                            })),
                    )
                    .child(
                        button("fix-agent-toolbar", "Fix with agent")
                            .icon(Icon::Edit)
                            .small()
                            .disabled_because(
                                (!group.comments.iter().any(|note| !note.resolved))
                                    .then_some("Nothing open to fix"),
                            )
                            .on_click(cx.listener({
                                let project = project.clone();
                                move |this, _, window, cx| {
                                    this.fix_with_agent(
                                        &project,
                                        &ref_name_fix,
                                        tip_fix.clone(),
                                        window,
                                        cx,
                                    )
                                }
                            })),
                    )
                    .child(
                        button("submit-review-toolbar", "Submit")
                            .icon(Icon::ArrowUpRight)
                            .small()
                            .on_click(cx.listener({
                                let project = project.clone();
                                move |this, _, window, cx| {
                                    this.submit_review(
                                        &project,
                                        &ref_name_sub,
                                        tip_sub.clone(),
                                        window,
                                        cx,
                                    )
                                }
                            })),
                    )
                    .child(
                        button("copy-review-toolbar", "Copy")
                            .icon(Icon::Copy)
                            .small()
                            .on_click(cx.listener({
                                let comments = group.comments.clone();
                                move |this, _, _, cx| {
                                    let markdown = crate::backend::review_markdown(&comments);
                                    crate::clipboard::copy_saying(
                                        &this.store,
                                        markdown,
                                        format!("Copied {branch_name}'s review as markdown"),
                                        cx,
                                    );
                                }
                            })),
                    ),
            );
        }

        // A branch picked: its contribution read-only, the comments pinned at their
        // lines. Nothing picked: one timeline of everything said.
        if let Some(filter) = self.reviews_filter.clone() {
            if let Some(group) = groups.iter().find(|group| group.branch == filter) {
                match self
                    .reviews_diffs
                    .get(&project)
                    .and_then(|by_branch| by_branch.get(&filter))
                    .filter(|(read_at, _)| *read_at == group.tip)
                {
                    Some((_, files)) => {
                        col = col.child(self.reviews_diff_column(group, files, theme, cx));
                    }
                    None => {
                        col = col.child(
                            div()
                                .px_2()
                                .py_1p5()
                                .text_color(theme.muted_foreground)
                                .child(format!("Reading {}'s diff…", group.branch)),
                        );
                    }
                }
            }
        } else {
            for (flat_ix, (_, ix, note, group)) in flat.iter().enumerate() {
                if note.resolved && !self.reviews_show_resolved {
                    continue;
                }
                col = col.child(self.review_card(
                    CardSpot {
                        group,
                        ix: *ix,
                        id: flat_ix,
                    },
                    theme,
                    cx,
                ));
            }
        }
        // One issue picked: its words and buttons open on the page's right, in the
        // beside region's detail pane (`project_beside` renders it); nothing picked:
        // the timeline reads the full width.
        self.reviews_scrolled(col)
    }

    /// The page's column in its scroll, with the viewport and the content's start
    /// measured, so stepping a card knows where to carry it.
    fn reviews_scrolled(&self, col: Div) -> AnyElement {
        let (viewport, content_top, app) = (
            self.reviews_viewport.clone(),
            self.reviews_content_top.clone(),
            self.app.clone(),
        );
        div()
            .size_full()
            .relative()
            .child(
                div()
                    .id("reviews-scroll")
                    .size_full()
                    .overflow_y_scroll()
                    .track_scroll(&self.reviews_scroll)
                    // The content's first row marks where the content starts in the
                    // window, in the same paint the cards mark themselves in, so a
                    // card's position becomes an offset in the content.
                    .child(
                        v_flex()
                            .child(
                                gpui::canvas(
                                    move |bounds, _, cx| {
                                        content_top
                                            .set(f32::from(bounds.top()) / Theme::get(cx).scale);
                                    },
                                    |_, _, _, _| {},
                                )
                                .flex_none(),
                            )
                            .child(col),
                    ),
            )
            // Beside the scroll, so it measures the viewport, which doesn't ride.
            .child(
                gpui::canvas(
                    move |bounds, window, cx| {
                        let height = f32::from(bounds.size.height) / Theme::get(cx).scale;
                        if viewport.replace(height) != height {
                            app.update_later(window, cx, |_, _, cx| cx.notify());
                        }
                    },
                    |_, _, _, _| {},
                )
                .absolute()
                .size_full(),
            )
            .into_any_element()
    }

    /// The cards the page last painted, top down, with where each stands in the
    /// content.
    fn reviews_order(&self) -> Vec<((String, usize, i64), f32)> {
        let map = self.reviews_card_y.borrow();
        let Some(painted) = map.values().map(|(paint, _)| *paint).max() else {
            return Vec::new();
        };
        let mut order: Vec<_> = map
            .iter()
            .filter(|(_, (paint, _))| *paint == painted)
            .map(|(key, (_, y))| (key.clone(), *y))
            .collect();
        order.sort_by(|(_, a), (_, b)| a.total_cmp(b));
        order
    }

    /// The page's issue stepper: where the selection stands among the page's
    /// `issues`, with the ones beside it a click away.
    fn reviews_stepper(&self, issues: usize, theme: &Theme, cx: &Context<Self>) -> AnyElement {
        if issues == 0 {
            return div().into_any_element();
        }
        let at = self.reviews_expanded.as_ref().and_then(|key| {
            self.reviews_order()
                .iter()
                .position(|(other, _)| other == key)
        });
        let label = match at {
            Some(at) => format!("{} / {issues}", at + 1),
            None => format!("– / {issues}"),
        };
        h_flex()
            .justify_end()
            .items_center()
            .gap_2()
            .px_2()
            .pb_1()
            .text_xs()
            .text_color(theme.muted_foreground)
            .child(label)
            .child(
                icon_button("reviews-step-up", Icon::ChevronUp)
                    .small()
                    .disabled_because(matches!(at, Some(0)).then_some("Nothing before it"))
                    .tooltip("Previous issue")
                    .on_click(cx.listener(|this, _, _, cx| this.step_review(-1, cx))),
            )
            .child(
                icon_button("reviews-step-down", Icon::ChevronDown)
                    .small()
                    .disabled_because(
                        at.is_some_and(|at| at + 1 == issues)
                            .then_some("Nothing after it"),
                    )
                    .tooltip("Next issue")
                    .on_click(cx.listener(|this, _, _, cx| this.step_review(1, cx))),
            )
            .into_any_element()
    }

    /// Step the selection to the issue beside the current one, carrying it into view.
    fn step_review(&mut self, dir: i32, cx: &mut Context<Self>) {
        let order = self.reviews_order();
        if order.is_empty() {
            return;
        }
        let next = match self.reviews_expanded.clone() {
            None => {
                let pick = if dir < 0 { order.last() } else { order.first() };
                pick.cloned()
            }
            Some(current) => match (dir, order.iter().position(|(key, _)| *key == current)) {
                (-1, Some(at)) if at > 0 => order.get(at - 1).cloned(),
                (1, Some(at)) if at + 1 < order.len() => order.get(at + 1).cloned(),
                _ => None,
            },
        };
        let Some((key, y)) = next else {
            return;
        };
        self.reviews_expanded = Some(key.clone());
        // The pane beside the page reads the picked branch's diff; make sure it's in.
        if let Some(Selection::Project(project)) = self.selection()
            && let Some(branch) = self
                .reviews
                .get(&project)
                .and_then(|groups| {
                    groups
                        .iter()
                        .find(|group| group.ref_name.as_bstr() == key.0.as_bytes())
                })
                .map(|group| group.branch.clone())
        {
            self.load_reviews_diff(&project, Some(branch.as_str()), cx);
        }
        // Level the card's top with the content's start, with a little room above it.
        let target = (y - self.reviews_content_top.get() - 8.).max(0.);
        let scale = Theme::get(cx).scale;
        self.reviews_scroll.set_offset(gpui::point(
            crate::ui::fixed(0.),
            crate::ui::fixed(target * scale),
        ));
        cx.notify();
    }

    /// A comment card, clickable to select: it washes, and the issue's words and buttons
    /// open on the page's right, in the detail pane.
    fn review_card(&self, spot: CardSpot<'_>, theme: &Theme, cx: &Context<Self>) -> AnyElement {
        let CardSpot { group, ix, id } = spot;
        let Some(note) = group.comments.get(ix) else {
            return div().into_any_element();
        };
        let ref_key = group.ref_name.to_string();
        let expanded = self.reviews_expanded.as_ref() == Some(&(ref_key.clone(), ix, note.at));
        let at = note.at;
        let (card_y, key, painted) = (
            self.reviews_card_y.clone(),
            (ref_key.clone(), ix, note.at),
            self.reviews_gen.clone(),
        );
        let card = div()
            .id(("review-card", id))
            .cursor_pointer()
            .hover(|card| card.bg(theme.border_subtle))
            // The picked issue washes, as a list's selected row does.
            .when(expanded, |card| card.bg(theme.primary_wash_strong))
            .on_click(cx.listener({
                let branch = group.branch.clone();
                move |this, _, _, cx| {
                    let picking =
                        this.reviews_expanded.as_ref() != Some(&(ref_key.clone(), ix, at));
                    this.reviews_expanded = if picking {
                        Some((ref_key.clone(), ix, at))
                    } else {
                        None
                    };
                    // The pane beside the page reads this branch's diff; make sure it's
                    // in (the loader keeps its own cache and inflight guard).
                    if picking && let Some(Selection::Project(project)) = this.selection() {
                        this.load_reviews_diff(&project, Some(branch.as_str()), cx);
                    }
                    cx.notify();
                }
            }));
        // The branch the comment belongs to, where more than one shows at once.
        let row = div()
            .flex()
            .flex_col()
            .child(
                div()
                    .text_xs()
                    .text_color(theme.muted_foreground)
                    .px(dp(10.))
                    .pt(dp(2.))
                    .child(group.branch.clone()),
            )
            .child(Self::comment_card(note, theme));
        let card = card
            .relative()
            .child(row)
            // Where the card stands, for the stepper's order and its scroll.
            .child(
                gpui::canvas(
                    move |bounds, _, cx| {
                        let y = f32::from(bounds.top()) / Theme::get(cx).scale;
                        card_y.borrow_mut().insert(key.clone(), (painted.get(), y));
                    },
                    |_, _, _, _| {},
                )
                .absolute()
                .inset_0(),
            );
        card.into_any_element()
    }

    /// The issue the page's selection names, resolved against the groups as painted:
    /// its group, its note's place, and the sha a resolve anchors on when the branch's
    /// diff is the one showing.
    pub(super) fn reviews_selected<'a>(
        &self,
        groups: &'a [ReviewGroup],
    ) -> Option<(
        &'a ReviewGroup,
        usize,
        &'a crate::backend::ReviewComment,
        Option<String>,
    )> {
        let (ref_key, ix, at) = self.reviews_expanded.as_ref()?;
        let group = groups
            .iter()
            .find(|group| group.ref_name.as_bstr() == ref_key.as_bytes())?;
        let note = group.comments.get(*ix).filter(|note| note.at == *at)?;
        // The branch whose diff the page carries anchors a resolve at its tip; a card
        // read in the plain timeline has no place of its own to resolve on.
        let anchored = self
            .reviews_filter
            .as_ref()
            .filter(|filter| filter.as_str() == group.branch)
            .map(|_| group.tip.clone());
        Some((group, *ix, note, anchored))
    }

    /// The Reviews page's detail, when an issue is picked: what the diff pane shows
    /// instead of a diff. `None` off Reviews or with nothing picked.
    pub(super) fn reviews_pane(&self, theme: &Theme, cx: &Context<Self>) -> Option<AnyElement> {
        let project = match self.selection() {
            Some(Selection::Project(project)) => project,
            _ => return None,
        };
        if self.project_tab() != ProjectTab::Reviews {
            return None;
        }
        let groups = self.reviews.get(&project)?;
        let (group, ix, note, anchored) = self.reviews_selected(groups)?;
        Some(
            div()
                .flex_1()
                .min_w_0()
                .h_full()
                .child(self.reviews_detail_pane(&project, (group, ix, note, anchored), theme, cx))
                .into_any_element(),
        )
    }

    /// The picked issue, opened on the page's right: who said it and where it pins,
    /// the words at size, its replies under it, and the actions a card used to carry.
    pub(super) fn reviews_detail_pane(
        &self,
        project: &ProjectId,
        picked: (
            &ReviewGroup,
            usize,
            &crate::backend::ReviewComment,
            Option<String>,
        ),
        theme: &Theme,
        cx: &Context<Self>,
    ) -> AnyElement {
        let (group, ix, note, anchor_sha) = picked;
        let id = ix;
        let pins = match note.line {
            Some(line) => format!("{} · line {line}", note.file),
            None => format!("{} · whole file", note.file),
        };
        let pane = v_flex()
            .size_full()
            .child(
                v_flex()
                    .px(dp(12.))
                    .pt(dp(10.))
                    .pb(dp(8.))
                    .gap_1()
                    .border_b_1()
                    .border_color(theme.border)
                    .child(
                        div()
                            .text_xs()
                            .text_color(theme.muted_foreground)
                            .child(group.branch.clone()),
                    )
                    .child(
                        h_flex()
                            .items_center()
                            .gap_2()
                            .child(
                                div()
                                    .text_xs()
                                    .text_color(theme.muted_foreground)
                                    .child(format!("{} · {}", note.author, pins)),
                            )
                            .when(note.resolved, |row| {
                                row.child(
                                    div()
                                        .text_xs()
                                        .px(dp(6.))
                                        .py(dp(1.))
                                        .rounded(dp(4.))
                                        .bg(theme.primary_wash)
                                        .text_color(theme.muted_foreground)
                                        .child("Resolved"),
                                )
                            }),
                    ),
            )
            .child(
                div()
                    .px(dp(12.))
                    .py(dp(8.))
                    .text_sm()
                    .child(note.text.clone()),
            );
        let replies: Vec<&crate::backend::ReviewComment> = group
            .comments
            .iter()
            .filter(|reply| reply.reply_to == Some(ix))
            .collect();
        let pane = if replies.is_empty() {
            pane
        } else {
            let mut list = v_flex().px(dp(12.)).pb(dp(8.)).gap_1();
            for reply in replies {
                list = list.child(
                    v_flex()
                        .pl(dp(8.))
                        .border_l_2()
                        .border_color(theme.border)
                        .gap_1()
                        .child(
                            div()
                                .text_xs()
                                .text_color(theme.muted_foreground)
                                .child(reply.author.clone()),
                        )
                        .child(div().text_sm().child(reply.text.clone())),
                );
            }
            pane.child(list)
        };
        let actions = h_flex()
            .items_center()
            .gap_2()
            .px(dp(12.))
            .pb(dp(10.))
            .child(
                button(("reply-comment", id), "Reply")
                    .icon(Icon::Edit)
                    .small()
                    .on_click(cx.listener({
                        let project = project.clone();
                        let file = note.file.clone();
                        move |this, _, window, cx| {
                            this.reviews_expanded = None;
                            this.comment_on_file(
                                &project,
                                file.clone(),
                                None,
                                Some(ix),
                                window,
                                cx,
                            );
                        }
                    })),
            )
            .child(
                button(
                    ("resolve-comment", id),
                    if note.resolved { "Reopen" } else { "Resolve" },
                )
                .icon(if note.resolved {
                    Icon::Undo
                } else {
                    Icon::Tick
                })
                .small()
                .on_click(cx.listener({
                    let project = project.clone();
                    let file = note.file.clone();
                    let line = note.line;
                    let at = note.at;
                    let resolve = !note.resolved;
                    move |this, _, _, cx| {
                        this.reviews_expanded = None;
                        let anchor = match anchor_sha.as_ref() {
                            Some(sha) => this
                                .store
                                .read(cx)
                                .path(&project)
                                .map(|path| (path, sha.clone())),
                            None => this.comment_anchor(&project, cx),
                        };
                        let outcome = anchor.map(|(path, sha)| {
                            crate::backend::resolve_review_note(
                                &path, &sha, &file, line, at, resolve,
                            )
                        });
                        match outcome {
                            Some(Ok(n)) if n > 0 => this.load_reviews(&project, cx),
                            Some(_) => this.store.update(cx, |store, cx| {
                                store.snack("The note moved; refresh and retry", cx)
                            }),
                            None => this.store.update(cx, |store, cx| {
                                store.snack("No place to resolve it on", cx)
                            }),
                        }
                    }
                })),
            )
            .child(
                button(("open-comment", id), "Open in diff")
                    .icon(Icon::ArrowUpRight)
                    .small()
                    .on_click(cx.listener({
                        let ref_name = group.ref_name.clone();
                        move |this, _, window, cx| {
                            this.reviews_expanded = None;
                            this.show_tab(ProjectTab::Branches, window, cx);
                            this.focus_branch(ref_name.clone(), cx);
                        }
                    })),
            );
        let pane = pane.child(actions);
        // The code the note speaks of, the note's own lines washed: the branch's diff
        // carries it once the pick has read it in. It fills the pane's rest and scrolls.
        let files = self
            .reviews_diffs
            .get(project)
            .and_then(|by_branch| by_branch.get(&group.branch))
            .filter(|(tip, _)| tip.as_str() == group.tip.as_str())
            .map(|(_, files)| files.clone());
        let pane = match files
            .as_deref()
            .and_then(|files| reviews_pane_code(note, files, theme))
        {
            Some(code) => pane.child(
                div()
                    .id(("reviews-pane-code", id))
                    .flex_1()
                    .min_h_0()
                    .overflow_y_scroll()
                    .border_t_1()
                    .border_color(theme.border)
                    .child(code),
            ),
            None => pane,
        };
        pane.into_any_element()
    }

    /// The filtered branch's diff, read-only: its files, hunks, and lines as a reader
    /// reads them, the branch's comments pinned under the lines they speak of. Lines
    /// are acted on on the Branches page's diff; here a reader judges what the branch
    /// brings.
    fn reviews_diff_column(
        &self,
        group: &ReviewGroup,
        files: &std::sync::Arc<Vec<FileDiff>>,
        theme: &Theme,
        cx: &Context<Self>,
    ) -> AnyElement {
        let visible: Vec<usize> = (group.comments.iter().enumerate())
            .filter(|(_, note)| !note.resolved || self.reviews_show_resolved)
            .map(|(ix, _)| ix)
            .collect();
        // The cards bucketed by where they pin, so the diff streams once, in order.
        let mut top: HashMap<usize, Vec<usize>> = HashMap::new();
        let mut at_line: HashMap<(usize, usize, usize), Vec<usize>> = HashMap::new();
        let mut ends: HashMap<usize, Vec<usize>> = HashMap::new();
        let mut orphans: Vec<usize> = Vec::new();
        for (ix, place) in comment_placements(&group.comments, &visible, files) {
            match place {
                Some((f_ix, Place::Top)) => {
                    top.entry(f_ix).or_default().push(ix);
                }
                Some((f_ix, Place::Line(h_ix, r_ix))) => {
                    at_line.entry((f_ix, h_ix, r_ix)).or_default().push(ix);
                }
                Some((f_ix, Place::End)) => {
                    ends.entry(f_ix).or_default().push(ix);
                }
                None => orphans.push(ix),
            }
        }
        let card = |ix: usize| self.review_card(CardSpot { group, ix, id: ix }, theme, cx);
        let mut col = v_flex();
        for (f_ix, file) in files.iter().enumerate() {
            let mut header = h_flex()
                .items_center()
                .gap_2()
                .px(dp(10.))
                .py(dp(6.))
                .border_b_1()
                .border_color(theme.border)
                .child(
                    div()
                        .flex_1()
                        .overflow_x_hidden()
                        .text_ellipsis()
                        .child(file.file.path.clone()),
                );
            if !matches!(file.file.kind, ChangeKind::Modified) {
                header = header.child(
                    div()
                        .text_xs()
                        .text_color(theme.muted_foreground)
                        .child(file.file.kind.word()),
                );
            }
            if let DiffBody::Hunks { added, removed, .. } = &file.body {
                header = header
                    .child(
                        div()
                            .text_xs()
                            .text_color(theme.derived.diff_added)
                            .child(format!("+{added}")),
                    )
                    .child(
                        div()
                            .text_xs()
                            .text_color(theme.derived.diff_removed)
                            .child(format!("−{removed}")),
                    );
            }
            col = col.child(header);
            for ix in top.remove(&f_ix).unwrap_or_default() {
                col = col.child(card(ix));
            }
            match &file.body {
                DiffBody::Hunks { hunks, .. } => {
                    for (h_ix, hunk) in hunks.iter().enumerate() {
                        col = col.child(
                            div()
                                .px(dp(10.))
                                .py(dp(2.))
                                .font_family(theme.diff_font.clone())
                                .text_off_scale(theme.code_text)
                                .text_color(theme.muted_foreground)
                                .bg(theme.border_subtle)
                                .child(hunk.header.clone()),
                        );
                        let rows = hunk.lead.iter().chain(&hunk.lines).chain(&hunk.tail);
                        for (r_ix, line) in rows.enumerate() {
                            col = col.child(diff_line_row(line, theme, false));
                            for ix in at_line.remove(&(f_ix, h_ix, r_ix)).unwrap_or_default() {
                                col = col.child(card(ix));
                            }
                        }
                    }
                }
                _ => {
                    col = col.child(
                        div()
                            .px(dp(10.))
                            .py(dp(6.))
                            .text_xs()
                            .text_color(theme.muted_foreground)
                            .child("Binary — not shown here"),
                    );
                }
            }
            for ix in ends.remove(&f_ix).unwrap_or_default() {
                col = col.child(card(ix));
            }
        }
        // A file the branch's diff no longer carries, whose comments still stand.
        for ix in orphans {
            let Some(note) = group.comments.get(ix) else {
                continue;
            };
            col = col.child(
                div()
                    .px(dp(10.))
                    .py(dp(6.))
                    .border_b_1()
                    .border_color(theme.border)
                    .text_xs()
                    .text_color(theme.muted_foreground)
                    .child(format!("{} — not in the diff any more", note.file)),
            );
            col = col.child(card(ix));
        }
        col.into_any_element()
    }

    /// Point the agent at this branch whole: whatever comments are pinned stay its
    /// checklist, and with none it reads the branch's contribution fresh. One poke,
    /// the review comes back to Jean's chat.
    fn start_agent_review(
        &mut self,
        project: &ProjectId,
        ref_name: &FullName,
        tip: String,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let Some(path) = self.store.read(cx).path(project) else {
            return;
        };
        let branch = ref_name.to_string();
        let notes = backend::review_notes(&path, &tip);
        let (count, open) = (
            notes.len(),
            notes.iter().filter(|note| !note.resolved).count(),
        );
        let sent_note = format!("Agent review of {ref_name} started");
        let (pass_project, pass_branch, pass_tip) = (project.clone(), branch.clone(), tip.clone());
        let _hermes = cx.spawn(async move |this, cx| {
            let sent = backend::run(move || {
                backend::hermes_submit(&path, &branch, &tip, count, open, "review_start")
            })
            .await;
            this.update(cx, |this, cx| {
                let note = match sent {
                    Ok(()) => {
                        this.agent_pass = Some(AgentPass {
                            project: pass_project,
                            ref_name: pass_branch,
                            started_tip: pass_tip,
                            landed: None,
                        });
                        sent_note
                    }
                    Err(err) => format!("Agent review didn't start: {err}"),
                };
                this.store.update(cx, |store, cx| store.snack(note, cx));
            })
            .ok();
        });
        self._hermes_load = _hermes;
    }

    /// Send the branch's open issues back through the gateway: the agent fixes them,
    /// commits, and re-reviews at the new tip, so the loop closes without Jean
    /// relaying anything by hand.
    fn fix_with_agent(
        &mut self,
        project: &ProjectId,
        ref_name: &FullName,
        tip: String,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let Some(path) = self.store.read(cx).path(project) else {
            return;
        };
        let branch = ref_name.to_string();
        let notes: Vec<crate::backend::ReviewComment> = backend::review_notes(&path, &tip)
            .into_iter()
            .filter(|note| !note.resolved)
            .collect();
        let sent_note = format!("Fix pass on {ref_name} started");
        let (pass_project, pass_branch, pass_tip) = (project.clone(), branch.clone(), tip.clone());
        let _hermes = cx.spawn(async move |this, cx| {
            let sent =
                backend::run(move || backend::hermes_fix(&path, &branch, &tip, &notes)).await;
            this.update(cx, |this, cx| {
                let note = match sent {
                    Ok(()) => {
                        this.agent_pass = Some(AgentPass {
                            project: pass_project,
                            ref_name: pass_branch,
                            started_tip: pass_tip,
                            landed: None,
                        });
                        sent_note
                    }
                    Err(err) => format!("Fix pass didn't start: {err}"),
                };
                this.store.update(cx, |store, cx| store.snack(note, cx));
            })
            .ok();
        });
        self._hermes_load = _hermes;
    }

    /// What the Branches page offers for its branch `ref_name`, as right-clicking it does.
    pub(crate) fn branch_menu_items(
        &self,
        project: &ProjectId,
        ref_name: &FullName,
        cx: &Context<Self>,
    ) -> Vec<MenuItem> {
        // While it's listed.
        let Some(branch) = self.listed_branch(project, ref_name) else {
            return Vec::new();
        };
        let local = branch.local;
        let mut items = vec![
            MenuItem::command(&ApplyBranch, cx),
            MenuItem::command(&NewWorktreeFromBranch, cx),
            MenuItem::command(&OpenPullRequest, cx),
            MenuItem::command(&CopyBranchName, cx).separated(),
            MenuItem::command(&EditDescription, cx),
        ];
        // Merging goes into what's checked out, which another branch of this list can,
        // wherever it's local: git stops conflicted into the review of the merge.
        let head = self.store.read(cx).workspace(project).and_then(|ws| {
            ws.branches_in(&Checkout::Main)
                .next()
                .map(|head| (head.ref_name.clone(), head.name.clone()))
        });
        // A plain repo with nothing applied still has git's own checked-out branch to
        // merge into.
        let head = head.or_else(|| {
            let path = self.store.read(cx).path(project)?;
            let ref_name = backend::checked_out_branch(&path)?;
            let name = ref_name
                .as_bstr()
                .to_str()
                .ok()?
                .strip_prefix("refs/heads/")?
                .to_owned();
            Some((Some(ref_name), name))
        });
        // A branch handed to the agent whole: pinned comments or a fresh read, the
        // review lands in Jean's chat either way.
        if local && let Some(branch) = self.listed_branch(project, ref_name) {
            let tip = branch.tip.0.to_string();
            let (detail, project, ref_name) =
                (cx.entity().downgrade(), project.clone(), ref_name.clone());
            items.push(
                MenuItem::new("Start agent review", move |_, window, cx| {
                    (detail.update(cx, |detail, cx| {
                        detail.start_agent_review(&project, &ref_name, tip.clone(), window, cx)
                    }))
                    .ok();
                })
                .separated(),
            );
        }
        // The review comments pinned to this branch go to Hermes with one poke, which
        // starts the pass where Jean's chat is, no relaying by hand.
        if local && let Some((tip, _count, open)) = self.review_at_tip(project, ref_name, cx) {
            let (detail, project, ref_name) =
                (cx.entity().downgrade(), project.clone(), ref_name.clone());
            items.push(
                MenuItem::new(
                    format!("Submit review to Hermes ({open} open)"),
                    move |_, window, cx| {
                        (detail.update(cx, |detail, cx| {
                            detail.submit_review(&project, &ref_name, tip.clone(), window, cx)
                        }))
                        .ok();
                    },
                )
                .separated(),
            );
        }
        // The review as markdown, for pasting it wherever people and agents read, with
        // the checkboxes saying what's done.
        if local {
            let branch = self.listed_branch(project, ref_name);
            let path = self.store.read(cx).path(project);
            if let (Some(branch), Some(path)) = (branch, path) {
                let tip = branch.tip.0.to_string();
                if !backend::review_notes(&path, &tip).is_empty() {
                    let store = self.store.clone();
                    items.push(
                        MenuItem::new("Copy review as markdown", move |_, _, cx| {
                            let markdown = crate::backend::review_markdown(&backend::review_notes(
                                &path, &tip,
                            ));
                            crate::clipboard::copy_saying(
                                &store,
                                markdown,
                                "Copied the review as markdown",
                                cx,
                            );
                        })
                        .separated(),
                    );
                }
            }
        }
        let head = head.filter(|(head_ref, _)| head_ref.as_ref() != Some(ref_name));
        if local && let Some((_, head_name)) = head {
            let (detail, project, ref_name) =
                (cx.entity().downgrade(), project.clone(), ref_name.clone());
            items.insert(
                1,
                MenuItem::new(format!("Merge into {head_name}"), move |_, window, cx| {
                    (detail.update(cx, |detail, cx| {
                        detail.merge_other_branch(&project, &ref_name, window, cx)
                    }))
                    .ok();
                })
                .separated(),
            );
        }
        // Of this branch wherever the keys are: its ⋯ gives them to the diff.
        if local {
            let (detail, project, ref_name) =
                (cx.entity().downgrade(), project.clone(), ref_name.clone());
            let delete = MenuItem::keyed("Delete branch", &Discard, cx, move |_, window, cx| {
                (detail.update(cx, |detail, cx| {
                    detail.delete_other_branch(&project, &ref_name, window, cx)
                }))
                .ok();
            });
            items.push(delete.found_by(BRANCH_ALIASES).danger().separated());
        }
        items
    }

    /// What right-clicking the row the Branches page's list has selected offers, a branch or
    /// one of its commits, and where that row is while it shows. A stack's caption has none.
    pub(super) fn branches_page_menu(
        &self,
        project: &ProjectId,
        cx: &Context<Self>,
    ) -> Option<(Vec<MenuItem>, Option<Bounds<Pixels>>)> {
        let branches = self.branches_for(project)?;
        let branch = branches.selected_branch().filter(|_| !branches.stack)?;
        let items = match branches.commit {
            Some(_) => branch_commit_items(cx),
            None => self.branch_menu_items(project, &branch.ref_name, cx),
        };
        let rows = self.branch_rows(branches, cx);
        let row = rows.iter().position(|row| is_selected(branches, row));
        Some((
            items,
            row.and_then(|row| shown_row(&self.branches_scroll, row)),
        ))
    }

    /// Select commit `id` of `ref_name`, keeping the picks when it's one of them, and offer
    /// to copy it, or them, into the workspace, or its ID.
    fn branch_commit_menu(
        &mut self,
        ref_name: &FullName,
        id: CommitId,
        at: Point<Pixels>,
        cx: &mut Context<Self>,
    ) {
        match self.page_branches_mut() {
            Some(branches) if branches.picked.contains(&id) => {
                branches.commit = Some(id);
                self.show_picked(cx);
            }
            _ => self.select_branch_commit(ref_name, id, cx),
        }
        self.open_menu(at, move |_, cx| branch_commit_items(cx), cx);
    }

    /// Start cherry-picking the selected commit, with the others picked, into the workspace,
    /// in the navigator, which steps through where copies of them can go.
    fn copy_branch_commit(
        &mut self,
        project: &ProjectId,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let Some((branches, id)) =
            (self.branches_for(project)).and_then(|branches| Some((branches, branches.commit?)))
        else {
            return;
        };
        let copies = branches.cherry_picks(id);
        if copies.is_empty() {
            return;
        }
        let project = project.clone();
        self.app.update_later(window, cx, move |app, window, cx| {
            app.cherry_pick(project, Moving::Copies(copies), window, cx)
        });
    }

    /// Return on the list: apply the selected branch, as its menu's Apply does.
    fn apply_selected_branch(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let Some(project) = self.on_tab(ProjectTab::Branches) else {
            return;
        };
        if let Some(ref_name) = (self.selected_other_branch(&project)).map(|b| b.ref_name.clone()) {
            self.apply_branch(&project, &ref_name, window, cx)
        }
    }

    fn apply_branch(
        &mut self,
        project: &ProjectId,
        ref_name: &FullName,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let Some(branch) = self.listed_branch(project, ref_name) else {
            return;
        };
        let (project, ref_name, name) = (
            project.clone(),
            branch.ref_name.clone(),
            branch.name.clone(),
        );
        self.app.update_later(window, cx, move |app, window, cx| {
            app.apply_other_branch(&project, ref_name, name, window, cx)
        });
    }

    fn delete_other_branch(
        &mut self,
        project: &ProjectId,
        ref_name: &FullName,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let Some(branch) = self.listed_branch(project, ref_name).filter(|b| b.local) else {
            return;
        };
        let ref_name = branch.ref_name.clone();
        let (project, name, tip) = (project.clone(), branch.name.clone(), branch.tip);
        let detail = cx.entity().downgrade();
        self.app.update_later(window, cx, move |app, window, cx| {
            app.confirm_then(
                Some(Selection::Project(project.clone())),
                format!("Delete branch {name}?"),
                "Its commits go too, unless a remote has them. Undo can't bring back a branch \
                 outside the workspace.",
                "Delete",
                window,
                cx,
                move |app, cx| {
                    app.store.update(cx, |store, cx| {
                        let overlay = Overlay {
                            branches: HashSet::from([ref_name.clone()]),
                            ..Overlay::default()
                        };
                        let (gone, listed_in) = (ref_name.clone(), project.clone());
                        let remove = backend::DeleteBranchAndCommits {
                            branch: ref_name,
                            tip: Some(tip),
                        };
                        store.apply(
                            &project,
                            "Delete branch",
                            overlay,
                            remove,
                            // Out of the list now: reading the branches again, as their
                            // refs changed, lands after the overlay is gone.
                            move |store, (), cx| {
                                (detail.update(cx, |detail, _| {
                                    if let Some(branches) = detail.branches.get_mut(&listed_in) {
                                        branches.list.retain(|b| b.ref_name != gone);
                                    }
                                }))
                                .ok();
                                // The overview, rather than its diff, once it's gone: after
                                // this update of the store, which the list reads.
                                let detail = detail.clone();
                                cx.defer(move |cx| {
                                    (detail
                                        .update(cx, |detail, cx| detail.select_shown_branch(cx)))
                                    .ok();
                                });
                                // The oplog can't bring it back, so ⌘Z won't try.
                                store.keep_last_snapshot(cx);
                                store.snack("Branch deleted", cx)
                            },
                            cx,
                        )
                    })
                },
            )
        });
    }

    /// Merge local branch `ref_name` into what's checked out. Where git stops conflicted,
    /// reading the repo again is what lands in the merge review, as after a terminal merge.
    fn merge_other_branch(
        &mut self,
        project: &ProjectId,
        ref_name: &FullName,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let Some(branch) = self.listed_branch(project, ref_name).filter(|b| b.local) else {
            return;
        };
        let ref_name = branch.ref_name.clone();
        let (project, name) = (project.clone(), branch.name.clone());
        // The dev harness drives the merge without the native confirm, which its synthetic
        // clicks can't reach.
        if cfg!(feature = "dev-script") {
            self.merge_confirmed(&project, &ref_name, cx);
            return;
        }
        self.app.update_later(window, cx, move |app, window, cx| {
            app.confirm_then(
                Some(Selection::Project(project.clone())),
                format!("Merge {name}?"),
                "Where git stops conflicted, the merge review opens: what each side \
                 says, a decision at a time.",
                "Merge",
                window,
                cx,
                move |app, cx| {
                    app.store.update(cx, |store, cx| {
                        let merged_name = name.clone();
                        store.apply(
                            &project,
                            "Merge",
                            Overlay::default(),
                            backend::MergeBranchIntoHead { branch: ref_name },
                            move |store, outcome, cx| match outcome {
                                backend::MergeOutcome::Conflicted => store.snack(
                                    format!("Merging {merged_name} — review what each side says"),
                                    cx,
                                ),
                                backend::MergeOutcome::Merged => {
                                    store.snack(format!("Merged {merged_name}"), cx)
                                }
                                backend::MergeOutcome::UpToDate => {
                                    store.snack(format!("{merged_name} is already in"), cx)
                                }
                            },
                            cx,
                        );
                    });
                },
            );
        });
    }

    /// The merge, once it's been confirmed: the op runs and says how it went.
    fn merge_confirmed(
        &mut self,
        project: &ProjectId,
        ref_name: &FullName,
        cx: &mut Context<Self>,
    ) {
        let Some(branch) = self.listed_branch(project, ref_name).filter(|b| b.local) else {
            return;
        };
        let name = branch.name.clone();
        let (project, ref_name) = (project.clone(), ref_name.clone());
        self.store.update(cx, |store, cx| {
            store.apply(
                &project,
                "Merge",
                Overlay::default(),
                backend::MergeBranchIntoHead { branch: ref_name },
                move |store, outcome, cx| match outcome {
                    backend::MergeOutcome::Conflicted => {
                        store.snack(format!("Merging {name} — review what each side says"), cx)
                    }
                    backend::MergeOutcome::Merged => store.snack(format!("Merged {name}"), cx),
                    backend::MergeOutcome::UpToDate => {
                        store.snack(format!("{name} is already in"), cx)
                    }
                },
                cx,
            );
        });
    }

    /// Ask for local branch `ref_name`'s description and keep it where Git does.
    fn edit_branch_description(
        &mut self,
        project: &ProjectId,
        ref_name: &FullName,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let Some(branch) = self.listed_branch(project, ref_name).filter(|b| b.local) else {
            return;
        };
        let title = format!("Describe {}", branch.name);
        let current = branch.description.clone().unwrap_or_default();
        let input = cx.new(|cx| {
            let mut input = TextInput::new("What this branch is for", true, cx);
            input.load(current, cx);
            input.select_all_text(cx);
            input
        });
        let (project, ref_name) = (project.clone(), ref_name.to_owned());
        let detail = cx.entity().downgrade();
        self.app.update_later(window, cx, move |app, window, cx| {
            let place = app
                .store
                .read(cx)
                .place(&Selection::Project(project.clone()));
            app.open_prompt(
                Some(place),
                &title,
                Some(crate::ui::keys_text(
                    "Git keeps it as the branch's description, where git branch \
                     --edit-description does. Leave it empty to remove it. ⌘↩ saves it.",
                )),
                "Save",
                input,
                None,
                None,
                window,
                cx,
                move |app, text, _, cx| {
                    let text = text.trim().to_owned();
                    let (saved, gone, listed_in) =
                        (text.clone(), ref_name.clone(), project.clone());
                    app.store.update(cx, |store, cx| {
                        store.apply(
                            &project,
                            "Describe branch",
                            Overlay::default(),
                            DescribeBranch {
                                branch: ref_name,
                                description: text,
                            },
                            // Its refs didn't change, so the list isn't read again.
                            move |_, (), cx| {
                                (detail.update(cx, |detail, cx| {
                                    let listed =
                                        (detail.branches.get_mut(&listed_in)).and_then(|b| {
                                            b.list.iter_mut().find(|b| b.ref_name == gone)
                                        });
                                    if let Some(branch) = listed {
                                        branch.description = (!saved.is_empty()).then_some(saved);
                                    }
                                    cx.notify();
                                }))
                                .ok();
                            },
                            cx,
                        )
                    })
                },
            )
        });
    }

    pub(super) fn render_branches_side(
        &self,
        project: &ProjectId,
        theme: &Theme,
        window: &Window,
        cx: &Context<Self>,
    ) -> AnyElement {
        let Some(branches) = self.branches.get(project) else {
            return loading_state("Loading branches…", theme, cx);
        };
        if let Some(err) = &branches.failed {
            let title = "Couldn't list the branches".to_owned();
            return list_empty(Illustration::Papers, title, error_summary(err), theme, cx);
        }
        if self.project_tab() == ProjectTab::Reviews {
            return self.render_reviews_page(project, branches, theme, cx);
        }
        let filters = self.branch_filters(project, branches, window, cx);
        let rows = self.branch_rows(branches, cx);
        let ref_at = |ix: usize| branches.list.get(ix).map(|b| b.ref_name.clone());
        let (rows, places) = self.page_folds.place(
            rows,
            |row| match *row {
                Row::Stack(top, ..) => ref_at(top).map(PageFold::Stack),
                Row::Branch(ix, _) => ref_at(ix).map(PageFold::Branch),
                Row::Heading(..) | Row::Commit(..) => None,
            },
            |head, row| match (head, row) {
                (Row::Stack(..), Row::Branch(_, stacked) | Row::Commit(_, _, stacked)) => *stacked,
                (Row::Branch(ix, _), Row::Commit(of, ..)) => ix == of,
                _ => false,
            },
            |head| rows_under(&self.branches_scroll, head, theme),
        );
        // The tree's guides: a stack's branches on its line, as they build on each other, and
        // each branch's commits a level under it. A heading starts the tree again.
        let guides = chain_guides(
            &(rows.iter())
                .map(|row| match *row {
                    Row::Heading(..) | Row::Stack(..) => (0, false),
                    Row::Branch(_, stacked) => (usize::from(stacked), stacked),
                    Row::Commit(_, _, stacked) => (1 + usize::from(stacked), false),
                })
                .collect::<Vec<_>>(),
        );
        let brief_titles: HashMap<String, String> = (branches.list.iter())
            .filter(|_| self.branches_with_brief.as_ref() == Some(project))
            .filter_map(|branch| {
                let known = self.store.read(cx).brief_at(project, &branch.name)?;
                Some((branch.name.clone(), known.found.as_ref()?.title.clone()))
            })
            .collect();
        // Not while that's all it lists, which needs no saying.
        let briefed: std::collections::HashSet<String> = (branches.list.iter())
            .filter(|_| self.store.read(cx).briefs && brief_titles.is_empty())
            .filter(|branch| {
                (self.store.read(cx).brief_at(project, &branch.name))
                    .is_some_and(|known| known.found.is_some())
            })
            .map(|branch| branch.name.clone())
            .collect();
        // The label of the day scrolled into, pinned over the list's top once its own has
        // scrolled away, as the project's history has it.
        let heads = |row: &Row| matches!(row, Row::Heading(..));
        let (pinned, push, scrolled) = pinned_label(
            &self.branches_scroll,
            &rows,
            heads,
            |row| match row {
                Row::Heading(_, true) => theme.sizes.control + GROUP_GAP,
                _ => theme.sizes.control,
            },
            |row| match row {
                Row::Heading(_, true) => GROUP_GAP,
                _ => 0.,
            },
            theme,
        );
        let sticky = pinned
            .and_then(|ix| match rows.get(ix)? {
                Row::Heading(day, _) => Some(group_label(
                    "branches-sticky",
                    day.clone(),
                    None,
                    None,
                    theme,
                )),
                _ => None,
            })
            .map(|label| list_sticky_header(label.build(theme), theme));
        let list = if rows.is_empty() {
            self.no_branches(branches, theme, cx)
        } else {
            let shown = project.clone();
            self.restore_side_top(&self.branches_scroll, rows.len(), cx);
            let list = side_list(
                rows.len(),
                &self.branches_scroll,
                "branches-scrollbar",
                cx,
                move |this, ix| (this.page_folds).moved(places.get(ix).and_then(Option::as_ref)),
                move |this, ix, theme, window, cx| {
                    let branches = this.branches_for(&shown)?;
                    let solid = has_keys(&this.side_focus, window, cx);
                    let (depth, guides) = guides
                        .get(ix)
                        .map_or((0, Vec::new()), |guides| (guides.len(), guides.clone()));
                    let detail = cx.entity().downgrade();
                    Some(match rows.get(ix)? {
                        // Each day after the first opens on a gap, 🍑 But UI's empty divider.
                        Row::Heading(day, divided) => v_flex()
                            .mx(dp(SIDE_INSET))
                            .when(*divided, |el| el.pt(dp(GROUP_GAP)))
                            .child(
                                group_label(
                                    ("branches-heading", ix),
                                    day.clone(),
                                    None,
                                    None,
                                    theme,
                                )
                                .build(theme),
                            )
                            .into_any_element(),
                        // As the navigator's caption, its branches on its line under it: a
                        // click selects it and its chevron folds them away; folded, it names
                        // its top branch.
                        row @ Row::Stack(top, count, folded) => {
                            let selected = is_selected(branches, row);
                            let top_branch = branches.list.get(*top)?;
                            let top_ref = top_branch.ref_name.clone();
                            let fold = top_ref.clone();
                            stack_caption(
                                ("stack-caption", ix),
                                *count,
                                title(top_branch).into_owned(),
                                Some(*folded),
                                theme,
                            )
                            .selected(selected, solid)
                            .on_toggle(move |_, cx| {
                                (detail.update(cx, |this, cx| this.toggle_stack(&fold, cx))).ok();
                            })
                            .build(theme)
                            .mx(dp(SIDE_INSET))
                            .on_click(cx.listener(move |this, _, _, cx| {
                                this.select_stack(top_ref.clone(), cx)
                            }))
                            .into_any_element()
                        }
                        row @ Row::Commit(branch_ix, commit_ix, _) => {
                            let ref_name = branches.list.get(*branch_ix)?.ref_name.clone();
                            let (_, commits) = branches.commits.get(&ref_name)?;
                            let commit = commits.get(*commit_ix)?;
                            let id = commit.id;
                            let label = crate::ui::commit_title(&commit.title);
                            let selected = is_selected(branches, row) || is_picked(branches, row);
                            let joined = match selected && !branches.picked.is_empty() {
                                true => {
                                    let picked_at = |ix: Option<usize>| {
                                        (ix.and_then(|ix| rows.get(ix)))
                                            .is_some_and(|row| is_picked(branches, row))
                                    };
                                    (picked_at(ix.checked_sub(1)), picked_at(Some(ix + 1)))
                                }
                                false => (false, false),
                            };
                            let by = match &commit.agent {
                                Some(agent) => format!(
                                    "Committed by {}, written by {}",
                                    commit.author, agent.name
                                ),
                                None => format!("Authored by {}", commit.author),
                            };
                            let menu_ref = ref_name.clone();
                            let row = commit_item(
                                ("other-commit", ix),
                                label.clone(),
                                CommitPlace::Pushed,
                                commit.merge,
                                false,
                                theme,
                            )
                            .depth(depth, guides)
                            .flush(true)
                            .selected(selected, solid)
                            .author(
                                div()
                                    .id(("other-commit-author", ix))
                                    .child(byline_avatar(
                                        &commit.author,
                                        &commit.email,
                                        commit.agent.as_ref(),
                                        14.,
                                        theme,
                                    ))
                                    .tooltip(Tooltip::text(by)),
                            );
                            crate::ui::joined(row.build(theme), joined, solid, theme)
                                .mx(dp(SIDE_INSET))
                                .aria_label(label)
                                .on_click(cx.listener(move |this, event: &ClickEvent, _, cx| {
                                    let held = event.modifiers();
                                    match held.secondary() || held.shift {
                                        true => {
                                            this.pick_branch_commit(&ref_name, id, held.shift, cx)
                                        }
                                        false => this.select_branch_commit(&ref_name, id, cx),
                                    }
                                }))
                                .on_mouse_down(
                                    MouseButton::Right,
                                    cx.listener(move |this, event: &MouseDownEvent, _, cx| {
                                        let at = event.position;
                                        this.branch_commit_menu(&menu_ref, id, at, cx)
                                    }),
                                )
                                .into_any_element()
                        }
                        row @ Row::Branch(branch_ix, _) => {
                            let branch = branches.list.get(*branch_ix)?;
                            let selected = is_selected(branches, row);
                            let ref_name = branch.ref_name.clone();
                            // As the navigator's branch_item: its pull request's glyph and
                            // number before its title; merged, as a merged request shows, once
                            // the target has it all.
                            let pr = (branch.review.as_ref()).map(|review| {
                                let state = match review.state {
                                    ReviewState::Draft => PullRequestState::Draft,
                                    ReviewState::Open => PullRequestState::Open,
                                    ReviewState::Closed => PullRequestState::Closed,
                                    ReviewState::Merged => PullRequestState::Merged,
                                };
                                (review.number, state)
                            });
                            let merged = match &branch.review {
                                Some(review) => review.state == ReviewState::Merged,
                                None => branch.ahead == Some(0),
                            };
                            // What's asked for is what's been explained, by what it's called.
                            let shown = (brief_titles.get(&branch.name))
                                .cloned()
                                .unwrap_or_else(|| title(branch).into_owned());
                            let row = branch_item(
                                ("other-branch", ix),
                                shown,
                                pr,
                                merged,
                                selected,
                                theme,
                            )
                            .depth(depth, guides)
                            .flush(true)
                            .selected(selected, solid);
                            // As in the navigator: a chevron folds its commits away, without
                            // selecting it, and a branch with none to show has a dash there.
                            let row = match branch.own_commits != Some(0) {
                                true => {
                                    let fold = ref_name.clone();
                                    row.fold(match branches.open.contains(&ref_name) {
                                        true => Fold::Open,
                                        false => Fold::Folded,
                                    })
                                    .on_toggle(
                                        move |_, cx| {
                                            (detail.update(cx, |this, cx| {
                                                this.toggle_branch(&fold, cx)
                                            }))
                                            .ok();
                                        },
                                    )
                                }
                                false => row.fold(Fold::Empty),
                            };
                            // That someone wrote a brief for it, quietly, as nothing else here
                            // would say.
                            let row = match briefed.contains(&branch.name) {
                                true => {
                                    let ref_name = ref_name.clone();
                                    row.meta(
                                        div()
                                            .id(("other-branch-brief", ix))
                                            .flex_none()
                                            .child(
                                                small_icon(Icon::Docs)
                                                    .text_color(theme.subtle_foreground),
                                            )
                                            .tooltip(Tooltip::text("Read the brief"))
                                            .on_click(cx.listener(move |this, _, _, cx| {
                                                cx.stop_propagation();
                                                this.brief.first = true;
                                                this.select_other_branch(
                                                    Some(ref_name.clone()),
                                                    cx,
                                                );
                                            })),
                                    )
                                }
                                false => row,
                            };
                            // Who made its newest commit, to pick out a teammate's at a glance;
                            // a click lists only theirs.
                            let row = match branch.author.clone() {
                                Some(author) => {
                                    let tip = match &branch.agent {
                                        Some(agent) => format!(
                                            "Last commit by {author}, written by {}. Click \
                                             to list only theirs.",
                                            agent.name
                                        ),
                                        None => format!(
                                            "Last commit by {author}. Click to list only theirs."
                                        ),
                                    };
                                    row.author(
                                        div()
                                            .id(("other-branch-author", ix))
                                            .child(byline_avatar(
                                                &author,
                                                branch.email.as_deref().unwrap_or_default(),
                                                branch.agent.as_ref(),
                                                14.,
                                                theme,
                                            ))
                                            .tooltip(Tooltip::text(tip))
                                            .on_click(cx.listener(move |this, _, _, cx| {
                                                cx.stop_propagation();
                                                this.filter_person(Some(author.clone()), cx)
                                            })),
                                    )
                                }
                                None => row,
                            };
                            let (project, menu_ref) = (branches.project.clone(), ref_name.clone());
                            row.build(theme)
                                .mx(dp(SIDE_INSET))
                                // A click selects it; only the chevron, ⇧← and ⇧→ fold its
                                // commits, which are often not what's wanted.
                                .on_click(cx.listener(move |this, _, _, cx| {
                                    this.select_other_branch(Some(ref_name.clone()), cx)
                                }))
                                .on_mouse_down(
                                    MouseButton::Right,
                                    cx.listener(move |this, event: &MouseDownEvent, _, cx| {
                                        this.select_other_branch(Some(menu_ref.clone()), cx);
                                        this.branch_menu(&project, &menu_ref, event.position, cx)
                                    }),
                                )
                                .into_any_element()
                        }
                    })
                },
            );
            with_pinned_label(list.size_full(), sticky, push, scrolled, theme).into_any_element()
        };
        self.list_column(
            Self::step_branches,
            Some(Self::fold_branches),
            Some(Self::toggle_branches_fold),
            Some(Self::apply_selected_branch),
            cx,
        )
        .child(filters)
        .child(list)
        .into_any_element()
    }

    /// Register what the Branches page does to its opened branch and selected commit, from its
    /// list, the branch's header or its diff, as their menus offer it.
    pub(super) fn branches_page_actions(
        &self,
        el: Stateful<Div>,
        window: &Window,
        cx: &mut Context<Self>,
    ) -> Stateful<Div> {
        let Some(project) = self.on_tab(ProjectTab::Branches) else {
            return el;
        };
        let opened = self.selected_other_branch(&project);
        let (name, local) = (
            opened.map(|b| b.name.clone()),
            opened.is_some_and(|b| b.local),
        );
        let opened = opened.map(|b| b.ref_name.clone());
        let commit = self.selected_branch_commit(&project);
        // Not a merge, which can't be.
        let picks = (commit)
            .and_then(|id| Some(self.branches_for(&project)?.cherry_picks(id)))
            .is_some_and(|ids| !ids.is_empty());
        let el = el
            .when_some(name, |el, name| {
                clipboard::copy_on::<CopyBranchName>(el, &self.store, name)
            })
            .when_some(commit, |el, id| {
                clipboard::copy_on::<CopyCommitId>(el, &self.store, id.0.to_string())
            });
        el.when_some(opened, |el, ref_name| {
            let (described, deleted, worktree) =
                (project.clone(), project.clone(), project.clone());
            el.on_action(cx.listener(move |this, _: &ApplyBranch, window, cx| {
                this.apply_selected_branch(window, cx)
            }))
            .on_action(cx.listener(move |this, _: &NewWorktreeFromBranch, _, cx| {
                let create = backend::worktrees::CreateWorktree::On(ref_name.clone());
                (this.store).update(cx, |store, cx| store.create_worktree(&worktree, create, cx))
            }))
            // Only a local branch has a description, and can be deleted here.
            .when(local, |el| {
                el.on_action(cx.listener(move |this, _: &EditDescription, window, cx| {
                    if let Some(ref_name) = this.opened_branch(&described) {
                        this.edit_branch_description(&described, &ref_name, window, cx)
                    }
                }))
                // From its own row: not a commit's or a stack's, which offer no delete, or the
                // diff beside the list, where Discard takes what's there.
                .when(self.on_branch_row(&deleted, window), |el| {
                    el.on_action(cx.listener(move |this, _: &Discard, window, cx| {
                        if let Some(ref_name) = this.opened_branch(&deleted) {
                            this.delete_other_branch(&deleted, &ref_name, window, cx)
                        }
                    }))
                })
            })
        })
        .when(picks, |el| {
            el.on_action(cx.listener(move |this, _: &CherryPick, window, cx| {
                this.copy_branch_commit(&project, window, cx)
            }))
        })
    }

    /// Whether the filter menu's choices leave some branches out, as they don't at rest.
    fn menu_narrows(&self, branches: &Branches, cx: &App) -> bool {
        let prefs = &self.store.read(cx).prefs;
        branches.who.is_some()
            || self.branches_with_brief.as_ref() == Some(&branches.project)
            || branches.recency != Recency::Any
            || prefs.branches_status != BranchStatus::NotMerged
            || prefs.branches_local_only
    }

    /// List only the branches of `project` a brief is known of, or stop. They open on their briefs.
    pub(crate) fn filter_with_brief(&mut self, project: Option<ProjectId>, cx: &mut Context<Self>) {
        let on = project.is_some();
        self.branches_with_brief = project;
        if on {
            self.brief.first = true;
        }
        self.select_shown_branch(cx);
        // What's asked for is to read one, so the first is there to read.
        if let Some(first) = (self.page_branches())
            .filter(|branches| on && branches.selected.is_none())
            .and_then(|branches| {
                let kept = self.kept_in(branches, &branches.list, None, cx);
                let first = kept.first()?;
                Some(branches.list.get(*first)?.ref_name.clone())
            })
        {
            self.select_other_branch(Some(first), cx);
        }
        cx.notify();
    }

    /// The field over the list, as the project's history has it: the words typed, then the
    /// button whose menu picks whose branches, how recent and by their pull request, and Fetch;
    /// under them a tag for each filter picked, which takes it away, and a bin for them all.
    fn branch_filters(
        &self,
        project: &ProjectId,
        branches: &Branches,
        window: &Window,
        cx: &Context<Self>,
    ) -> gpui::Div {
        let theme = Theme::get(cx);
        let input = &self.branch_filter;
        let focused = gpui::Focusable::focus_handle(input, cx).is_focused(window);
        // Lit while the filters aren't as they are at rest.
        let narrowed = self.menu_narrows(branches, cx);
        let field = h_flex()
            .gap(dp(4.))
            .child(field_leading(input, Icon::Search, focused, theme.sizes.control, theme).flex_1())
            .child(
                filter_menu("list-filters", "Branch filters", narrowed).on_click(cx.listener(
                    |this, event: &ClickEvent, _, cx| {
                        this.open_menu(
                            event.position(),
                            |this, cx| this.branch_filter_items(cx),
                            cx,
                        )
                    },
                )),
            )
            .children(self.fetch_button(project, cx));
        let prefs = &self.store.read(cx).prefs;
        let person = branches.who.clone().map(|who| {
            tag("branches-who", who.clone())
                .lead(author_avatar(&who, &email_of(branches, &who), 16., theme))
                .on_remove(cx.listener(|this, _, _, cx| this.filter_person(None, cx)))
        });
        let recency = (branches.recency != Recency::Any).then(|| {
            tag("branches-recency", branches.recency.label())
                .icon(Icon::Calendar)
                .on_remove(cx.listener(|this, _, _, cx| this.filter_recency(Recency::Any, cx)))
        });
        let status = (STATUSES.iter())
            .find(|(status, _)| *status == prefs.branches_status)
            .filter(|(status, _)| *status != BranchStatus::NotMerged)
            .map(|(_, name)| {
                tag("branches-status", *name).icon(Icon::Pr).on_remove(
                    cx.listener(|this, _, _, cx| this.filter_status(BranchStatus::NotMerged, cx)),
                )
            });
        let local = prefs.branches_local_only.then(|| {
            tag("branches-local", "Only local")
                .icon(Icon::Branch)
                .on_remove(cx.listener(|this, _, _, cx| this.only_local(false, cx)))
        });
        let with_brief =
            (self.branches_with_brief.as_ref() == Some(&branches.project)).then(|| {
                tag("branches-with-brief", "With a brief")
                    .icon(Icon::Docs)
                    .on_remove(cx.listener(|this, _, _, cx| this.filter_with_brief(None, cx)))
            });
        let tags: Vec<AnyElement> = [person, recency, status, local, with_brief]
            .into_iter()
            .flatten()
            .map(|tag| tag.build(theme).into_any_element())
            .collect();
        let clear_all =
            (tags.len() > 1).then(|| cx.listener(|this, _, _, cx| this.clear_branch_filters(cx)));
        side_filters().child(filter_input(
            "branch-filters",
            field,
            None,
            tags,
            &self.branch_tags_scroll,
            clear_all,
            // The list's ground, which the tags fade into.
            theme.background,
        ))
    }

    /// List only the local branches, or every one.
    fn only_local(&mut self, on: bool, cx: &mut Context<Self>) {
        (self.store).update(cx, |store, cx| {
            store.set_prefs(|prefs| prefs.branches_local_only = on, cx)
        });
        self.select_shown_branch(cx);
        cx.notify();
    }

    /// Let go of every filter the tags show, keeping the words typed.
    fn clear_branch_filters(&mut self, cx: &mut Context<Self>) {
        if let Some(branches) = self.page_branches_mut() {
            branches.who = None;
            branches.recency = Recency::Any;
        }
        self.branches_with_brief = None;
        (self.store).update(cx, |store, cx| {
            store.set_prefs(
                |prefs| {
                    prefs.branches_status = BranchStatus::NotMerged;
                    prefs.branches_local_only = false;
                },
                cx,
            )
        });
        self.select_shown_branch(cx);
        cx.notify();
    }

    /// What the list shows without a branch to list: that every one is applied, or that the
    /// filters hide them.
    fn no_branches(&self, branches: &Branches, theme: &Theme, cx: &Context<Self>) -> AnyElement {
        if branches.list.is_empty() {
            let empty = "Every branch is applied".to_owned();
            return list_empty(Illustration::Cactus, empty, "", theme, cx);
        }
        let query = self.branch_filter.read(cx).text();
        list_filtered_out(query, ("branch", "branches"), theme, cx)
    }

    /// Whose branches the list shows, how recently changed, and which by their pull request,
    /// each choice with how many it would show; and whether only local ones.
    fn branch_filter_items(&self, cx: &mut Context<Self>) -> Vec<MenuItem> {
        let Some(branches) = self.page_branches() else {
            return Vec::new();
        };
        let prefs = &self.store.read(cx).prefs;
        // This page's, which needn't be the home tile's.
        let this = cx.entity();
        let person = |who: Option<String>, label: String, n: usize| {
            let ticked = branches.who == who;
            let this = this.clone();
            MenuItem::new(label, move |_, _, cx| {
                let who = who.clone();
                this.update(cx, |detail, cx| detail.filter_person(who, cx));
            })
            .ticked(ticked)
            .detail(n.to_string())
        };
        let people = self.branch_people(branches, cx);
        // The one picked stays offered, however few branches it has.
        let offered = people
            .iter()
            .enumerate()
            .filter(|(ix, (name, ..))| *ix < PEOPLE_IN_MENU || branches.who.as_ref() == Some(name));
        // Each says how many picking them lists, not the People card's count of recent work.
        let anyone = self.kept_in(branches, &branches.list, Some(Facet::Who), cx);
        let theirs = |name: &String| {
            (anyone.iter().filter_map(|ix| branches.list.get(*ix)))
                .filter(|branch| branch.people.contains(name))
                .count()
        };
        let mut items = vec![person(None, "Anyone".to_owned(), anyone.len()).under("Person")];
        items.extend(
            offered.map(|(_, (name, ..))| person(Some(name.clone()), name.clone(), theirs(name))),
        );
        let today = upstream::day_of(crate::ui::now());
        let any_time = self.kept_in(branches, &branches.list, Some(Facet::Recency), cx);
        for (ix, recency) in Recency::ALL.into_iter().enumerate() {
            let n = (any_time.iter())
                .filter_map(|ix| branches.list.get(*ix))
                .filter(|branch| recency.keeps(branch.time, today))
                .count();
            let this = this.clone();
            let item = MenuItem::new(recency.label(), move |_, _, cx| {
                this.update(cx, |detail, cx| detail.filter_recency(recency, cx));
            })
            .ticked(branches.recency == recency)
            .detail(n.to_string());
            items.push(match ix {
                0 => item.under("Last activity"),
                _ => item,
            });
        }
        let statuses = self.status_counts(branches, cx).into_iter().zip(STATUSES);
        for (ix, ((status, n), (_, label))) in statuses.enumerate() {
            let this = this.clone();
            let item = MenuItem::new(label, move |_, _, cx| {
                this.update(cx, |detail, cx| detail.filter_status(status, cx));
            })
            .ticked(prefs.branches_status == status)
            .detail(n.to_string());
            items.push(match ix {
                0 => item.under("Pull request"),
                _ => item,
            });
        }
        items.push(
            MenuItem::command(&ShowOnlyLocalBranches, cx)
                .ticked(prefs.branches_local_only)
                .separated(),
        );
        if self.store.read(cx).briefs {
            let on = self.branches_with_brief.as_ref() == Some(&branches.project);
            let project = (!on).then(|| branches.project.clone());
            let this = this.clone();
            let n = self.kept_in(branches, &branches.list, Some(Facet::Brief), cx);
            items.push(
                MenuItem::new("With a brief", move |_, _, cx| {
                    let project = project.clone();
                    this.update(cx, |detail, cx| detail.filter_with_brief(project, cx));
                })
                .ticked(on)
                .detail(n.len().to_string()),
            );
        }
        items
    }

    /// The opened branch's header, beside the list over its diff where a picked commit's
    /// message goes, as the navigator heads a branch: what it's called, then its name, its
    /// pull request, its commits and who last worked on it, and its description under them.
    /// A stack's caption heads the stack: its branches, top first.
    pub(super) fn render_other_branch_header(
        &self,
        project: &ProjectId,
        theme: &Theme,
        cx: &Context<Self>,
    ) -> Option<AnyElement> {
        // What right-clicking its row offers, as a page's ⋯ does.
        let (p, r) = (
            project.clone(),
            self.selected_other_branch(project)?.ref_name.clone(),
        );
        // Its commands are the detail's, as a right-click on its row gives the list the keys.
        let menu = icon_button("branch-menu", Icon::Kebab).on_click(cx.listener(
            move |this, event: &ClickEvent, window, cx| {
                window.focus(&this.focus, cx);
                this.branch_menu(&p, &r, event.position(), cx)
            },
        ));
        let apply = apply_button(cx.entity().downgrade());
        let actions = h_flex().gap(dp(8.)).child(apply).child(menu);
        let (top, description) = self.other_branch_parts(project, actions, false, theme, cx)?;
        // And the rule along its bottom, which the diff starts below, as a commit's message.
        let height = measured(&self.target_message_height, &self.app, |bounds| {
            f32::from(bounds.size.height) + 1.
        });
        Some(
            v_flex()
                .relative()
                .flex_none()
                .gap(dp(8.))
                .px(dp(16.))
                .py(dp(12.))
                .border_b_1()
                .border_color(theme.border_subtle)
                .child(top)
                .children(description)
                .child(height)
                .into_any_element(),
        )
    }

    /// The opened branch's header, where the diff lists it first in place of
    /// the header: the same, its ⋯ reached through `entity`.
    pub(super) fn other_branch_message(
        &self,
        project: &ProjectId,
        entity: WeakEntity<Detail>,
        flat: bool,
        theme: &Theme,
        cx: &App,
    ) -> Option<(Div, Option<Div>)> {
        let (p, r) = (
            project.clone(),
            self.selected_other_branch(project)?.ref_name.clone(),
        );
        let apply = apply_button(entity.clone());
        let menu = icon_button("branch-menu", Icon::Kebab).on_click(
            move |event: &ClickEvent, window, cx| {
                let at = event.position();
                (entity.update(cx, |this, cx| {
                    window.focus(&this.focus, cx);
                    this.branch_menu(&p, &r, at, cx)
                }))
                .ok();
            },
        );
        let actions = h_flex().gap(dp(8.)).child(apply).child(menu);
        self.other_branch_parts(project, actions, flat, theme, cx)
    }

    /// How the file list names the opened branch, where the diff lists its header first: a
    /// stack by how many branches it has, a branch by its name.
    pub(super) fn other_branch_entry(&self, project: &ProjectId) -> Option<(Icon, String)> {
        let branches = self.branches_for(project)?;
        let branch = branches.selected_branch()?;
        Some(match branches.stack {
            true => {
                let count = (branches.list.iter())
                    .filter(|b| b.stack == branch.stack)
                    .count();
                (Icon::Stack, format!("Stack of {count}"))
            }
            false => (Icon::Branch, shown_name(branch).into_owned()),
        })
    }

    /// What the opened branch's header says, with `menu` for its ⋯: what it's called, beside
    /// the menu, over its name, its pull request, its commits and who last worked on it; and
    /// its description.
    fn other_branch_parts(
        &self,
        project: &ProjectId,
        menu: impl IntoElement,
        flat: bool,
        theme: &Theme,
        cx: &App,
    ) -> Option<(Div, Option<Div>)> {
        let branches = self.branches_for(project)?;
        let branch = branches.selected_branch()?;
        let target = (self.store.read(cx).workspace(project))
            .and_then(|ws| ws.target.as_ref())
            .map_or("the target".to_owned(), |target| target.name.clone());
        let stack: Vec<&OtherBranch> = (branches.list.iter())
            .filter(|b| b.stack == branch.stack)
            .collect();
        let (glyph, title) = match &branch.review {
            _ if branches.stack => (Icon::Stack, format!("Stack of {}", stack.len())),
            Some(review) if !review.title.is_empty() => (
                review::state_glyph(review.state, theme).0,
                review.title.clone(),
            ),
            _ => (Icon::Branch, shown_name(branch).into_owned()),
        };
        let name = match branches.stack {
            true => (stack.iter().map(|b| shown_name(b)))
                .collect::<Vec<_>>()
                .join(" ← "),
            false => shown_name(branch).into_owned(),
        };
        let review = (branch.review.as_ref())
            .filter(|_| !branches.stack)
            .map(|review| {
                let (state, tone) = match review.state {
                    ReviewState::Open => ("Open", MetaPartTone::Green),
                    ReviewState::Draft => ("Draft", MetaPartTone::Neutral),
                    ReviewState::Merged => ("Merged", MetaPartTone::Purple),
                    ReviewState::Closed => ("Closed", MetaPartTone::Red),
                };
                let (glyph, _) = review::state_glyph(review.state, theme);
                meta_part(glyph, tone, theme)
                    .flex_none()
                    .child(format!("{state} #{}", review.number))
            });
        let commits = match (branch.ahead, branches.stack) {
            (Some(0), false) => format!("in {target}"),
            (_, true) => (stack.iter().map(|b| b.own_commits).sum::<Option<usize>>()).map_or_else(
                || "commits uncounted".to_owned(),
                |own| plural(own, "commit"),
            ),
            // The history read ends before where it forked, as in a shallow clone.
            (_, false) => (branch.own_commits).map_or_else(
                || "commits uncounted".to_owned(),
                |own| plural(own, "commit"),
            ),
        };
        let byline = (branch.author.as_ref())
            .zip(branch.time)
            .map(|(author, time)| {
                let email = branch.email.as_deref().unwrap_or_default();
                byline(author, email, branch.agent.as_ref(), time, theme).flex_none()
            });
        let description = (branch.description.clone()).filter(|_| !branches.stack);
        let name_text = title_text(title.clone())
            .truncate()
            .when(flat, |el| el.text_h2());
        let top = v_flex()
            .min_w_0()
            .gap(dp(8.))
            .child(
                h_flex()
                    .justify_between()
                    .gap(dp(8.))
                    .child(page_title(glyph, theme).child(name_text))
                    .child(menu),
            )
            .child(
                meta_row(theme)
                    // Its name, unless the title already is.
                    .when(name != title, |el| {
                        el.child(
                            meta_item(Icon::Branch, theme)
                                .min_w_0()
                                .child(div().min_w_0().truncate().child(name)),
                        )
                    })
                    .children(review)
                    .child(meta_item(Icon::Commit, theme).flex_none().child(commits))
                    .children(byline),
            );
        let description = description.map(|description| {
            div()
                .text_13()
                .text_color(theme.muted_foreground)
                .whitespace_normal()
                .child(description)
        });
        Some((top, description))
    }

    /// The page's crumbs after "Branches": the selected stack or branch, and the commit of it
    /// selected.
    pub(super) fn branches_crumbs(&self, project: &ProjectId, crumbs: &mut Vec<Crumb>) {
        let Some(branch) = self.selected_other_branch(project) else {
            return;
        };
        if let Some(branches) = self.branches_for(project).filter(|b| b.stack) {
            let count = (branches.list.iter())
                .filter(|b| b.stack == branch.stack)
                .count();
            return crumbs.push((format!("Stack of {count}").into(), None));
        }
        let commit = self.picked_branch_commit(project);
        // Over a commit of it, the branch goes back to the branch.
        let back = commit.map(|_| CrumbTo::OtherBranch(branch.ref_name.clone()));
        crumbs.push((branch.name.clone().into(), back));
        if let Some(commit) = commit {
            crumbs.push((commit.id.short().into(), None));
        }
    }
}

/// What right-clicking a commit on the Branches page offers.
fn branch_commit_items(cx: &App) -> Vec<MenuItem> {
    vec![
        MenuItem::command(&CherryPick, cx),
        MenuItem::command(&CopyCommitId, cx),
    ]
}

fn is_selected(branches: &Branches, row: &Row) -> bool {
    let selected = |ix: usize| {
        (branches.list.get(ix)).is_some_and(|b| branches.selected.as_ref() == Some(&b.ref_name))
    };
    match *row {
        Row::Heading(..) => false,
        Row::Stack(top, ..) => selected(top) && branches.stack,
        Row::Branch(ix, _) => selected(ix) && !branches.stack && branches.commit.is_none(),
        Row::Commit(ix, commit, _) => {
            let commits = (branches.list.get(ix)).and_then(|b| branches.commits.get(&b.ref_name));
            selected(ix)
                && commits.and_then(|(_, c)| c.get(commit)).map(|c| c.id) == branches.commit
        }
    }
}

/// Whether `row` is a commit picked with others on the selected branch.
fn is_picked(branches: &Branches, row: &Row) -> bool {
    let Row::Commit(ix, commit, _) = *row else {
        return false;
    };
    let Some(ref_name) = branches.list.get(ix).map(|b| &b.ref_name) else {
        return false;
    };
    branches.selected.as_ref() == Some(ref_name)
        && (branches.commits.get(ref_name))
            .and_then(|(_, commits)| commits.get(commit))
            .is_some_and(|c| branches.picked.contains(&c.id))
}

/// `name`'s email, from any branch they made the newest commit of, filtered or not, applied
/// or not.
fn email_of(branches: &Branches, name: &str) -> String {
    (branches.list.iter().chain(&branches.applied))
        .find(|b| b.author.as_deref() == Some(name))
        .and_then(|b| b.email.clone())
        .unwrap_or_default()
}

/// What the list calls a branch, as the navigator does: its pull request's title once known,
/// else its name, a remote's as the remote names it (origin/…).
fn title(branch: &OtherBranch) -> Cow<'_, str> {
    (branch.review.as_ref())
        .map(|review| review.title.as_str())
        .filter(|title| !title.is_empty())
        .map_or_else(|| shown_name(branch), Cow::Borrowed)
}

/// A branch's name, a remote's as the remote names it (origin/…).
fn shown_name(branch: &OtherBranch) -> Cow<'_, str> {
    (branch.ref_name.as_bstr().strip_prefix(b"refs/remotes/"))
        .filter(|_| !branch.local)
        .map_or(Cow::Borrowed(branch.name.as_str()), |name| {
            name.to_str_lossy()
        })
}

/// Whether `status` keeps `branch`, by its pull request.
pub(super) fn status_keeps(status: BranchStatus, branch: &OtherBranch) -> bool {
    let state = branch.review.as_ref().map(|review| review.state);
    match status {
        BranchStatus::NotMerged => {
            !matches!(state, Some(ReviewState::Merged | ReviewState::Closed))
        }
        BranchStatus::Open => state == Some(ReviewState::Open),
        BranchStatus::Draft => state == Some(ReviewState::Draft),
        BranchStatus::Closed => state == Some(ReviewState::Closed),
        BranchStatus::NoPullRequest => state.is_none(),
        BranchStatus::Any => true,
    }
}

impl AppView {
    /// Apply `project`'s branch `ref_name`, shown as `name`, from outside the workspace: the
    /// Branches page's Apply.
    pub(crate) fn apply_other_branch(
        &mut self,
        project: &ProjectId,
        ref_name: FullName,
        name: String,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        // Applied, it would move under the archived worktree that has it checked out, leaving
        // that worktree's index behind for the agent's next commit there to take back, so that
        // worktree lets go of it first, once asked.
        let archived = (self.store.read(cx).workspace(project))
            .and_then(|ws| {
                (ws.archived_worktrees.iter())
                    .find(|(_, checked_out)| checked_out.as_ref() == Some(&ref_name))
            })
            .map(|(worktree, _)| worktree.clone());
        let (title, at) = (
            format!("Apply {name}?"),
            Selection::Project(project.clone()),
        );
        let (project, selected) = (project.clone(), project.clone());
        let (freeing, ask) = (
            archived.clone(),
            archived.map(|worktree| {
                format!(
                    "{name} is checked out in the archived worktree {worktree}, which stays on its \
                 last commit, without the branch."
                )
            }),
        );
        let apply = move |store: &mut Store, cx: &mut Context<Store>| {
            store.apply(
                &project,
                Label::new("Apply", format!("Apply {name}")),
                Overlay::default(),
                branches::ApplyBranch {
                    branch: ref_name,
                    freeing,
                },
                move |store, applied, cx| match &applied {
                    ApplyOutcome::Applied(local) | ApplyOutcome::AlreadyApplied(local) => {
                        store.select(Some(Selection::Branch(selected, Some(local.clone()))), cx);
                        // As when an agent applied it meanwhile.
                        if matches!(applied, ApplyOutcome::AlreadyApplied(_)) {
                            return store.snack(format!("{name} is already applied"), cx);
                        }
                        store.snack_undoable(format!("Applied {name}"), cx)
                    }
                    ApplyOutcome::Conflicts(stacks) => store.error(
                        format!("{name} wasn't applied"),
                        format!("It conflicts with {}", stacks.join(", ")),
                        cx,
                    ),
                },
                cx,
            )
        };
        match ask {
            None => self.store.update(cx, apply),
            Some(why) => {
                let run =
                    move |app: &mut AppView, cx: &mut Context<AppView>| app.store.update(cx, apply);
                self.confirm_then(Some(at), title, &why, "Apply", window, cx, run)
            }
        }
    }
}

/// The opened branch's Apply, its header's one primary action: every branch the page lists is
/// outside the workspace, so it always can. Outline, as it moves the branch rather than
/// finishing anything.
fn apply_button(entity: WeakEntity<Detail>) -> crate::ui::Button {
    button("branch-apply", "Apply")
        .tooltip_for("Apply to the workspace", &ApplyBranch)
        .on_click(move |_, window, cx| {
            (entity.update(cx, |this, cx| {
                window.focus(&this.focus, cx);
                this.apply_selected_branch(window, cx)
            }))
            .ok();
        })
}

/// The note's file as the branch's diff reads it, the note's lines washed: the
/// detail pane's look at the code the comment speaks of. A line note shows the
/// lines around it; a whole-file note shows the branch's whole contribution to
/// the file. `None` when the diff doesn't carry the file or the note's lines.
fn reviews_pane_code(
    note: &crate::backend::ReviewComment,
    files: &[FileDiff],
    theme: &Theme,
) -> Option<AnyElement> {
    let file = files.iter().find(|file| file.file.path == note.file)?;
    let (start, end) = match note.line {
        None => (None, None),
        Some(line) => (Some(line), Some(note.end.unwrap_or(line))),
    };
    let mut body = v_flex();
    let mut shown = 0usize;
    if let DiffBody::Hunks { hunks, .. } = &file.body {
        for hunk in hunks {
            let rows: Vec<&DiffLine> = hunk
                .lead
                .iter()
                .chain(&hunk.lines)
                .chain(&hunk.tail)
                .filter(|line| match (start, end) {
                    (Some(s), Some(e)) => line
                        .new
                        .is_some_and(|n| n.saturating_add(6) >= s && n <= e.saturating_add(6)),
                    _ => true,
                })
                .collect();
            if rows.is_empty() {
                continue;
            }
            shown += rows.len();
            body = body.child(
                div()
                    .px(dp(10.))
                    .py(dp(2.))
                    .font_family(theme.diff_font.clone())
                    .text_off_scale(theme.code_text)
                    .text_color(theme.muted_foreground)
                    .bg(theme.border_subtle)
                    .child(hunk.header.clone()),
            );
            for line in rows {
                let washed = line
                    .new
                    .is_some_and(|n| start.is_some_and(|s| n >= s) && end.is_some_and(|e| n <= e));
                body = body.child(diff_line_row(line, theme, washed));
            }
        }
    }
    if shown == 0 {
        return None;
    }
    let mut header = h_flex()
        .items_center()
        .gap_2()
        .px(dp(10.))
        .py(dp(6.))
        .border_b_1()
        .border_color(theme.border)
        .child(
            div()
                .flex_1()
                .overflow_x_hidden()
                .text_ellipsis()
                .child(file.file.path.clone()),
        );
    if !matches!(file.file.kind, ChangeKind::Modified) {
        header = header.child(
            div()
                .text_xs()
                .text_color(theme.muted_foreground)
                .child(file.file.kind.word()),
        );
    }
    if let DiffBody::Hunks { added, removed, .. } = &file.body {
        header = header
            .child(
                div()
                    .text_xs()
                    .text_color(theme.derived.diff_added)
                    .child(format!("+{added}")),
            )
            .child(
                div()
                    .text_xs()
                    .text_color(theme.derived.diff_removed)
                    .child(format!("−{removed}")),
            );
    }
    Some(v_flex().child(header).child(body).into_any_element())
}

/// A line as the Reviews page reads it: both numbers, then the text, washed as its
/// kind says. Read-only — the Branches page's diff is where lines are picked and
/// answered. `washed` marks the note's own lines, the pane's anchor highlight.
fn diff_line_row(line: &DiffLine, theme: &Theme, washed: bool) -> AnyElement {
    let look = crate::ui::diff::look(line.kind, false, theme);
    let width = crate::ui::diff::digit_width(theme) * 4.;
    let number = |n: Option<u32>| {
        div()
            .w(dp(width))
            .px_1()
            .text_off_scale(theme.code_text)
            .font_family(theme.diff_font.clone())
            .text_color(look.number)
            .child(n.map_or(String::new(), |n| n.to_string()))
    };
    let mut text = div()
        .flex_1()
        .min_w_0()
        .px_2()
        .text_off_scale(theme.code_text)
        .font_family(theme.diff_font.clone())
        .overflow_x_hidden()
        .child(crate::ui::diff::line_text(
            line,
            theme.background,
            Vec::new(),
            None,
            theme,
        ));
    if washed {
        text = text.bg(theme.primary_wash_strong);
    } else if let Some(bg) = look.bg {
        text = text.bg(bg);
    }
    h_flex()
        .overflow_x_hidden()
        .child(number(line.old))
        .child(number(line.new))
        .child(text)
        .into_any_element()
}

/// Where a comment pins in a branch's read-only diff, the comment by its index in
/// `comments`, only the indexes in `shown`: `Some` under the file at `file` — its
/// header, a rendered line, or the section's end, its line no longer in the diff —
/// and `None` when the diff doesn't carry the file any more.
fn comment_placements(
    comments: &[crate::backend::ReviewComment],
    shown: &[usize],
    files: &[FileDiff],
) -> Vec<(usize, Option<(usize, Place)>)> {
    let mut placements = Vec::with_capacity(shown.len());
    for &ix in shown {
        let Some(note) = comments.get(ix) else {
            continue;
        };
        let Some(f_ix) = files.iter().position(|file| file.file.path == note.file) else {
            placements.push((ix, None));
            continue;
        };
        let at = match note.line {
            None => Place::Top,
            Some(wanted) => {
                let mut at = Place::End;
                'search: for (h_ix, hunk) in files
                    .get(f_ix)
                    .into_iter()
                    .flat_map(|file| file.hunks())
                    .enumerate()
                {
                    let rows = hunk.lead.iter().chain(&hunk.lines).chain(&hunk.tail);
                    for (r_ix, row) in rows.enumerate() {
                        if row.new == Some(wanted) || (row.new.is_none() && row.old == Some(wanted))
                        {
                            at = Place::Line(h_ix, r_ix);
                            break 'search;
                        }
                    }
                }
                at
            }
        };
        placements.push((ix, Some((f_ix, at))));
    }
    placements
}

/// Where in a file's rendered section a comment pins.
#[derive(Debug, PartialEq, Eq)]
enum Place {
    /// Under the file's header: a file-level comment.
    Top,
    /// Under the row `r_ix` of hunk `h_ix`, the lead counted from the top.
    Line(usize, usize),
    /// At the section's end: its line is no longer in the diff.
    End,
}

#[cfg(test)]
mod review_diff_tests {
    use super::{Place, comment_placements};
    use crate::backend::{
        DiffBody, DiffLine, FileChange, FileDiff, Hunk, HunkKey, LineKind, ReviewComment,
    };

    fn diff_file(
        path: &str,
        lead: &[(LineKind, Option<u32>, Option<u32>)],
        lines: &[(LineKind, Option<u32>, Option<u32>)],
    ) -> FileDiff {
        let hunk = Hunk {
            key: HunkKey(but_core::HunkHeader {
                old_start: 1,
                old_lines: 1,
                new_start: 1,
                new_lines: 1,
            }),
            header: String::new(),
            patch: "".into(),
            lines: (lines.iter())
                .map(|(kind, old, new)| DiffLine::new(*kind, *old, *new, "text"))
                .collect(),
            scope: Vec::new(),
            lead: (lead.iter())
                .map(|(kind, old, new)| DiffLine::new(*kind, *old, *new, "lead"))
                .collect(),
            tail: Vec::new(),
        };
        FileDiff {
            file: FileChange::bare(path),
            body: DiffBody::Hunks {
                hunks: vec![hunk],
                added: 1,
                removed: 0,
                widest: [1, 1],
                conflicts: Vec::new(),
            },
            fingerprint: 0,
            annotated: true,
            scope_lines: None,
            drawing: None,
            made_by: Vec::new(),
        }
    }

    fn note(file: &str, line: Option<u32>) -> ReviewComment {
        let mut note = ReviewComment::bare(file, "says", "Jean", 1);
        note.line = line;
        note
    }

    #[test]
    fn a_file_level_comment_pins_at_the_header() {
        let files = [diff_file(
            "a.rs",
            &[],
            &[(LineKind::Context, Some(1), Some(1))],
        )];
        let notes = [note("a.rs", None)];
        assert_eq!(
            comment_placements(&notes, &[0], &files),
            vec![(0, Some((0, Place::Top)))]
        );
    }

    #[test]
    fn a_line_comment_pins_at_its_line() {
        let files = [diff_file(
            "a.rs",
            &[],
            &[
                (LineKind::Context, Some(1), Some(1)),
                (LineKind::Added, None, Some(2)),
                (LineKind::Context, Some(2), Some(3)),
            ],
        )];
        let notes = [note("a.rs", Some(2))];
        assert_eq!(
            comment_placements(&notes, &[0], &files),
            vec![(0, Some((0, Place::Line(0, 1))))]
        );
    }

    #[test]
    fn a_comment_pins_at_a_lead_line() {
        let files = [diff_file(
            "a.rs",
            &[(LineKind::Context, Some(2), Some(3))],
            &[(LineKind::Added, None, Some(4))],
        )];
        let notes = [note("a.rs", Some(3))];
        assert_eq!(
            comment_placements(&notes, &[0], &files),
            vec![(0, Some((0, Place::Line(0, 0))))]
        );
    }

    #[test]
    fn a_removed_line_pins_by_its_old_number() {
        let files = [diff_file(
            "a.rs",
            &[],
            &[(LineKind::Removed, Some(7), None)],
        )];
        let notes = [note("a.rs", Some(7))];
        assert_eq!(
            comment_placements(&notes, &[0], &files),
            vec![(0, Some((0, Place::Line(0, 0))))]
        );
    }

    #[test]
    fn a_line_out_of_the_diff_pins_at_the_end() {
        let files = [diff_file(
            "a.rs",
            &[],
            &[(LineKind::Context, Some(1), Some(1))],
        )];
        let notes = [note("a.rs", Some(99))];
        assert_eq!(
            comment_placements(&notes, &[0], &files),
            vec![(0, Some((0, Place::End)))]
        );
    }

    #[test]
    fn a_file_the_diff_lets_go_is_an_orphan() {
        let files = [diff_file(
            "a.rs",
            &[],
            &[(LineKind::Context, Some(1), Some(1))],
        )];
        let notes = [note("gone.rs", Some(1))];
        assert_eq!(comment_placements(&notes, &[0], &files), vec![(0, None)]);
    }

    #[test]
    fn comments_outside_shown_get_no_place() {
        let files = [diff_file(
            "a.rs",
            &[],
            &[(LineKind::Context, Some(1), Some(1))],
        )];
        let notes = [note("a.rs", None), note("a.rs", Some(1))];
        assert!(comment_placements(&notes, &[], &files).is_empty());
    }
}
