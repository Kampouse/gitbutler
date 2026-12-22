//! The only part of the app that talks to GitButler. Everything here is blocking and
//! meant to run on a background thread; results are plain [`model`] data.

pub mod accounts;
pub mod ai;
mod annotate;
pub mod askpass;
pub mod branches;
pub mod briefs;
pub mod cli;
pub mod conflicts;
#[cfg(unix)]
pub mod control;
mod diff;
pub mod edit;
pub mod favicon;
pub mod graph;
mod highlight;
pub mod history;
pub mod images;
mod intent;
pub mod links;
pub mod locks;
pub mod logs;
mod markers;
pub mod mesh;
pub mod metrics;
pub mod model;
mod ops;
pub mod rebuild;
pub mod reviews;
pub mod saved;
#[cfg(target_os = "macos")]
pub mod screenshot;
pub mod settings;
pub mod upstream;
pub mod watch;
pub mod worktrees;

use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::OnceLock;

use anyhow::{Context as _, Result};
use bstr::ByteSlice;
use but_core::{
    ChangeState, IgnoredWorktreeChange, IgnoredWorktreeTreeChangeStatus, TreeChange, TreeStatus,
};
use but_ctx::Context;
use hmac::Mac;
use sha2::Sha256;

pub use diff::{DiffSource, blame_lines, commit_paths, file_lines, load_diff};
pub use intent::{Intent, OpKind, apply, now_millis};
pub use model::*;
pub use ops::*;
pub use reviews::{refresh_checks, refresh_reviews};
pub use upstream::fetch;
pub use worktrees::reload_uncommitted;

/// Process-wide setup, before any other call.
pub fn init() {
    // Forge tokens live in the keychain under the app's identifier.
    but_api::platform::init_application_namespace(None).ok();
}

/// The runtime every GitButler call runs on. Its threads get big stacks: GitButler's
/// graph walks and async push futures are deep, especially in debug builds, and would
/// overflow the small stacks of the UI framework's own worker threads.
#[expect(
    clippy::expect_used,
    reason = "nothing GitButler does works without it, and only a system out of threads fails it"
)]
pub(crate) fn runtime() -> &'static tokio::runtime::Runtime {
    static RUNTIME: OnceLock<tokio::runtime::Runtime> = OnceLock::new();
    RUNTIME.get_or_init(|| {
        tokio::runtime::Builder::new_multi_thread()
            .worker_threads(2)
            .thread_stack_size(16 * 1024 * 1024)
            .enable_all()
            .thread_name("gitbutler")
            .build()
            .expect("tokio runtime starts")
    })
}

/// Run blocking GitButler work off the UI thread; await the result from anywhere.
pub fn run<T: Send + 'static>(
    work: impl FnOnce() -> Result<T> + Send + 'static,
) -> impl std::future::Future<Output = Result<T>> {
    let handle = runtime().spawn_blocking(work);
    async move { handle.await.context("GitButler task failed")? }
}

pub fn list_projects() -> Result<Vec<Project>> {
    let mut projects: Vec<Project> = but_api::legacy::projects::list_projects()?
        .into_iter()
        .filter_map(|entry| {
            let project: gitbutler_project::Project = entry.into();
            let git_dir = project.git_dir();
            let path = match git_dir.ends_with(".git") {
                true => git_dir.parent()?.to_owned(),
                // A submodule's is in its superproject's, and its config says where its files are.
                false => (gix::open_opts(git_dir, gix::open::Options::isolated()).ok())
                    .and_then(|repo| repo.workdir().map(Path::to_owned))
                    .unwrap_or_else(|| git_dir.to_owned()),
            };
            // Kept when the folder is gone, so the app can say so and offer to find it.
            Some(Project {
                id: project.id.to_string(),
                name: project.title.clone(),
                // When Git last wrote its reflog or index: a few file times, cheap enough for
                // every project, unlike reading its status.
                last_active: last_written(git_dir, &["logs/HEAD", "index"]),
                last_fetch: (project.project_data_last_fetch.as_ref())
                    .and_then(|fetch| fetch.timestamp().duration_since(std::time::UNIX_EPOCH).ok())
                    .map(|since| since.as_secs() as i64),
                path,
            })
        })
        .collect();
    projects.sort_by_key(|project| project.name.to_lowercase());
    Ok(projects)
}

/// When one of `files` was last written in the repository at `git_dir` or in one of its
/// linked worktrees, in seconds since the epoch. An empty one, as a failed fetch leaves
/// FETCH_HEAD, doesn't count.
fn last_written(git_dir: &Path, files: &[&str]) -> Option<i64> {
    let linked = std::fs::read_dir(git_dir.join("worktrees"))
        .into_iter()
        .flatten();
    std::iter::once(git_dir.to_owned())
        .chain(linked.flatten().map(|entry| entry.path()))
        .flat_map(|dir| files.iter().map(move |file| dir.join(file)))
        .filter_map(|file| file.metadata().ok())
        .filter(|metadata| metadata.len() > 0)
        .filter_map(|metadata| metadata.modified().ok())
        .max()
        .and_then(|at| at.duration_since(std::time::UNIX_EPOCH).ok())
        .map(|since| since.as_secs() as i64)
}

/// A folder that isn't in a Git repository, with the repositories right inside it, sorted, as
/// a folder of projects picked instead of one of them has. Without any, `git init` makes it one
/// to add.
#[derive(Debug)]
pub struct NotARepository(pub Vec<std::path::PathBuf>);

impl std::fmt::Display for NotARepository {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("It isn't a Git repository yet.")
    }
}

impl std::error::Error for NotARepository {}

/// Whether `path` is a folder inside a repository's checkout, not its top, that the
/// repository ignores and has no files of; `None` when it isn't in one below its top, or that
/// can't be read.
fn ignored_by_enclosing_repository(path: &Path) -> Option<bool> {
    use gix::worktree::stack::state::ignore::Source;
    let repo = gix::discover(path).ok()?;
    let (workdir, path) = (
        repo.workdir()?.canonicalize().ok()?,
        path.canonicalize().ok()?,
    );
    let inside = path
        .strip_prefix(&workdir)
        .ok()
        .filter(|p| !p.as_os_str().is_empty())?;
    let index = repo.index_or_empty().ok()?;
    // As a dotfiles repository has ~/.config/nvim, added despite ignoring everything.
    let inside_bstr = gix::path::into_bstr(inside).ok()?;
    let prefix = format!("{}/", gix::path::to_unix_separators_on_windows(inside_bstr));
    if (index.entries().iter()).any(|e| e.path(&index).starts_with(prefix.as_bytes())) {
        return Some(false);
    }
    let mut excludes =
        (repo.excludes(&index, None, Source::WorktreeThenIdMappingIfNotSkipped)).ok()?;
    let at = excludes
        .at_path(inside, Some(gix::index::entry::Mode::DIR))
        .ok()?;
    Some(at.is_excluded())
}

/// Register the repository at `path` with GitButler, so it shows up in [`list_projects()`].
/// Returns its id, and whether GitButler had it already, as from a folder inside it. A folder
/// that could become a repository, or that holds some, fails with [`NotARepository`].
pub fn add_project(path: &Path) -> Result<(String, bool)> {
    use AddProjectOutcome as O;
    use gitbutler_project::AddProjectOutcome;
    // As a home folder kept as a dotfiles repository, which ignores all but its dotfiles: the
    // folder isn't that repository's work, and adding it would watch the whole home folder.
    let outcome = match ignored_by_enclosing_repository(path) {
        Some(true) => O::NoDotGitDirectory,
        _ => but_api::legacy::projects::add_project_best_effort(path.to_owned())?,
    };
    let why = match outcome {
        O::Added(project) => return Ok((project.id.to_string(), false)),
        O::AlreadyExists(project) => return Ok((project.id.to_string(), true)),
        O::PathNotFound => "it doesn't exist",
        O::NotADirectory => "it isn't a folder",
        O::NotAGitRepository(_) | O::NoDotGitDirectory => {
            return Err(NotARepository(repositories_in(path)).into());
        }
        // A worktree of a bare clone has files, a layout some keep agents' worktrees in.
        O::BareRepository if gix::discover(path).is_ok_and(|repo| repo.workdir().is_some()) => {
            "it's a worktree of a bare repository, and GitButler needs one with a main worktree"
        }
        O::BareRepository | O::NoWorkdir => "it's a Git repository without files to work on",
        O::NonMainWorktree => "it's a linked worktree. Add the repository it belongs to",
        O::ReftableRefFormatUnsupported => "GitButler can't read its reftable references yet",
    };
    // The folder just picked, by name: a card has room for a few lines.
    let name = path.file_name().map_or(path.as_os_str(), |name| name);
    but_error::bail_precondition!("{} can't be added: {why}.", name.display())
}

/// The folders right inside `path` that are Git repositories, sorted.
fn repositories_in(path: &Path) -> Vec<std::path::PathBuf> {
    let mut found: Vec<_> = (std::fs::read_dir(path).into_iter().flatten().flatten())
        .map(|entry| entry.path())
        .filter(|path| path.join(".git").exists())
        .collect();
    found.sort();
    found
}

pub fn init_repository(path: &Path) -> Result<()> {
    gix::init(path)
        .with_context(|| format!("Couldn't make {} a Git repository", path.display()))?;
    Ok(())
}

/// Take the project out of GitButler. The repository stays as it is on disk.
pub fn remove_project(id: &str) -> Result<()> {
    but_api::legacy::projects::delete_project(id.parse().context("Invalid project id")?)
}

/// Tell GitButler the project `id` now lives at `path`, as after its folder moved.
pub fn relocate_project(id: &str, path: &Path) -> Result<()> {
    let request = gitbutler_project::UpdateRequest {
        path: Some(path.to_owned()),
        git_dir: Some(path.join(".git")),
        ..gitbutler_project::UpdateRequest::default_with_id(
            id.parse().context("Invalid project id")?,
        )
    };
    but_api::legacy::projects::update_project(request).map(|_| ())
}

/// Clone `url` into the folder `into`, which shouldn't exist yet.
pub fn clone(url: &str, into: &Path) -> Result<()> {
    runtime()
        .handle()
        .block_on(but_api::legacy::repo::git_clone_repository(
            url.to_owned(),
            into.to_owned(),
        ))
        .map_err(upstream::remote_failure)
}

/// Get a project ready to show: the first time, GitButler sets up its workspace
/// metadata, like which branch is the target.
pub fn activate(path: &Path) -> Result<()> {
    let mut ctx = open(path)?;
    but_api::legacy::projects::prepare_project_for_activation(&mut ctx)?;
    // As the CLI does: without a target, pushing and recording undo fail, so a new project
    // takes the one its remote suggests.
    if ctx.project_meta()?.target_ref.is_none() {
        let inferred = but_workspace::init::infer_default_target_ref(&*ctx.repo.get()?)?;
        if let Some(target) = inferred {
            let target = target.as_local_full_name_ref();
            // A checkout with no commits yet, as a new orphan branch is, can't take one until
            // it has some, and is still watched meanwhile: the next activation tries again.
            let unborn = ctx.repo.get()?.head()?.is_unborn();
            match but_api::workspace::set_target_ref_and_init_project(&mut ctx, target, None) {
                Err(err) if unborn => {
                    tracing::warn!("couldn't make {} the target: {err:#}", target.shorten())
                }
                set => set?,
            }
        }
    }
    Ok(())
}

pub(crate) fn open(path: &Path) -> Result<Context> {
    Context::open(path).with_context(|| format!("Couldn't open {}", path.display()))
}

/// The project's main checkout, or its linked `worktree` with that name.
fn checkout(ctx: &Context, worktree: Option<&bstr::BStr>) -> Result<gix::Repository> {
    let main = ctx.repo.get()?;
    match worktree {
        Some(name) => but_workspace::worktrees::open_worktree_repo(&main, name),
        None => Ok(main.clone()),
    }
}

/// The local branch a merge under way is bringing in, by MERGE_HEAD: what the merge review
/// links to, to show the branch's whole contribution from where it forked off the target.
/// None without a merge, or when no local branch sits at the merged tip.
pub fn merge_head_branch(path: &Path) -> Result<Option<FullName>> {
    let repo = checkout(&open(path)?, None)?;
    let Some(hex) = std::fs::read_to_string(repo.path().join("MERGE_HEAD"))
        .ok()
        .filter(|hex| !hex.trim().is_empty())
    else {
        return Ok(None);
    };
    let Ok(id) = gix::ObjectId::from_hex(hex.trim().as_bytes()) else {
        return Ok(None);
    };
    let Some(name) = repo
        .references()
        .ok()
        .map(|refs| {
            refs.prefixed("refs/heads/")
                .into_iter()
                .flatten()
                .flatten()
                .find(|branch| {
                    branch
                        .try_id()
                        .is_some_and(|tip| tip.as_bytes() == id.as_bytes())
                })
                .map(|branch| branch.name().to_owned())
        })
        .unwrap_or(None)
    else {
        return Ok(None);
    };
    Ok(Some(name))
}

/// The branch git has checked out in `path`, whatever the workspace makes of it.
pub fn checked_out_branch(path: &Path) -> Option<FullName> {
    let repo = checkout(&open(path).ok()?, None).ok()?;
    repo.head().ok()?.referent_name().map(FullName::from)
}

/// `origin`'s `owner/repository` on GitHub, as its remote URL names it.
fn github_repo(remote_url: &str) -> Option<(String, String)> {
    let rest = remote_url
        .strip_prefix("https://github.com/")
        .or_else(|| remote_url.strip_prefix("ssh://git@github.com/"))
        .or_else(|| remote_url.strip_prefix("git@github.com:"))?;
    let (owner, repository) = rest.split_once('/')?;
    let repository = repository.strip_suffix(".git").unwrap_or(repository);
    (!owner.is_empty() && !repository.is_empty()).then(|| (owner.to_owned(), repository.to_owned()))
}

/// Where GitHub shows `branch` of the checkout at `path` as a pull request would,
/// against the remote's default branch: the compare view, which needs no pull request.
pub fn github_compare_url(path: &Path, branch: &FullName) -> Option<String> {
    let repo = git2::Repository::open(path).ok()?;
    let url = repo.find_remote("origin").ok()?.url().ok()?.to_owned();
    let (owner, repository) = github_repo(&url)?;
    let short = branch
        .as_bstr()
        .to_str()
        .ok()?
        .strip_prefix("refs/heads/")?
        .replace('#', "%23")
        .replace('?', "%3F")
        .replace(' ', "%20");
    Some(format!(
        "https://github.com/{owner}/{repository}/compare/{short}"
    ))
}

/// Where this app hands a finished review to Hermes, which starts the pass and reports
/// back to Jean's chat, so he never leaves the app to be heard.
pub(crate) const HERMES_REVIEW_WEBHOOK: &str = "http://127.0.0.1:8644/webhooks/but-review";

/// The gateway runs on the machine the agent does, so another machine's app names it in
/// this file. Without the file, this machine's gateway.
pub(crate) fn hermes_webhook_url() -> String {
    let home = std::env::var("HOME").unwrap_or_default();
    std::fs::read_to_string(format!("{home}/.config/but-review/webhook-url"))
        .map(|url| url.trim().to_owned())
        .unwrap_or_else(|_| HERMES_REVIEW_WEBHOOK.to_owned())
}

/// Where the gateway keeps the secret this webhook signs with, as the app reads it.
pub(crate) fn hermes_webhook_secret() -> Result<String> {
    let home = std::env::var("HOME").context("no home directory")?;
    Ok(
        std::fs::read_to_string(format!("{home}/.config/but-review/webhook-secret"))?
            .trim()
            .to_owned(),
    )
}

/// Tell Hermes that `branch` at `tip` has `count` pinned review comments waiting, so the
/// agent's pass starts without Jean having to say so anywhere else. The loop stays local:
/// the agent reads the pinned notes and writes its report in the app's own git directory,
/// which `path` names, so nothing pushes anywhere. A GitHub name goes along when there is
/// one, for the agent's reading. Signed the way the gateway's webhook adapter checks:
/// HMAC-SHA256 over the raw body, `sha256=` prefixed.
pub fn hermes_submit(
    path: &Path,
    branch: &str,
    tip: &str,
    count: usize,
    open: usize,
    event: &str,
) -> Result<()> {
    let body = serde_json::json!({
        "event_type": event,
        "repo": repo_label(path),
        "path": path,
        "branch": branch,
        "tip": tip,
        "count": count,
        "open": open,
    })
    .to_string();
    hermes_post(&hermes_webhook_url(), &hermes_webhook_secret()?, body)
}

/// The repo's name as the gateway payloads carry it: GitHub's owner/name when the
/// origin points there, the folder's name when it doesn't.
fn repo_label(path: &Path) -> String {
    let repo = git2::Repository::open(path);
    let url = repo
        .as_ref()
        .ok()
        .and_then(|repo| repo.find_remote("origin").ok())
        .and_then(|remote| remote.url().ok().map(str::to_owned));
    url.as_deref()
        .and_then(github_repo)
        .map(|(owner, repository)| format!("{owner}/{repository}"))
        .unwrap_or_else(|| {
            path.file_name()
                .map(|name| name.to_string_lossy().into_owned())
                .unwrap_or_else(|| "repo".into())
        })
}

/// The fix pass's wire: the branch and its open issues, one line each, for the
/// agent to fix, commit, and re-review at the new tip. Signed like every event
/// the gateway routes.
pub fn hermes_fix(path: &Path, branch: &str, tip: &str, issues: &[ReviewComment]) -> Result<()> {
    hermes_fix_to(
        &hermes_webhook_url(),
        &hermes_webhook_secret()?,
        path,
        branch,
        tip,
        issues,
    )
}

/// The same, to an explicit URL and secret — the seam the wire test posts through.
fn hermes_fix_to(
    url: &str,
    secret: &str,
    path: &Path,
    branch: &str,
    tip: &str,
    issues: &[ReviewComment],
) -> Result<()> {
    let listed = issues
        .iter()
        .map(|note| match note.line {
            Some(line) => format!("- {} · line {line} — {}", note.file, note.text),
            None => format!("- {} · whole file — {}", note.file, note.text),
        })
        .collect::<Vec<_>>()
        .join("\n");
    let body = serde_json::json!({
        "event_type": "review_fix",
        "repo": repo_label(path),
        "path": path,
        "branch": branch,
        "tip": tip,
        "count": issues.len(),
        "open": issues.len(),
        "issues": listed,
    })
    .to_string();
    hermes_post(url, secret, body)
}

/// The URL stored for the review loop, if one is: `None` is the default gateway. The
/// settings page reads this, so its field can show what's in force.
pub(crate) fn review_webhook_url_stored() -> Option<String> {
    let home = std::env::var("HOME").ok()?;
    std::fs::read_to_string(format!("{home}/.config/but-review/webhook-url"))
        .ok()
        .map(|url| url.trim().to_owned())
}

/// The shared secret stored for the review loop, if one is.
pub(crate) fn review_webhook_secret_stored() -> Option<String> {
    let home = std::env::var("HOME").ok()?;
    std::fs::read_to_string(format!("{home}/.config/but-review/webhook-secret"))
        .ok()
        .map(|secret| secret.trim().to_owned())
}

/// Store the review loop's URL: `None` drops the file, which brings the default back.
pub(crate) fn set_review_webhook_url(url: Option<&str>) -> Result<()> {
    let home = std::env::var("HOME").context("no home directory")?;
    let dir = format!("{home}/.config/but-review");
    std::fs::create_dir_all(&dir)?;
    let path = format!("{dir}/webhook-url");
    match url {
        Some(url) => std::fs::write(&path, url.trim())?,
        None => std::fs::remove_file(&path).or_else(|err| {
            (err.kind() == std::io::ErrorKind::NotFound)
                .then_some(())
                .ok_or(err)
        })?,
    }
    Ok(())
}

/// Store the review loop's shared secret, readable by its owner only.
pub(crate) fn set_review_webhook_secret(secret: &str) -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let home = std::env::var("HOME").context("no home directory")?;
    let dir = format!("{home}/.config/but-review");
    std::fs::create_dir_all(&dir)?;
    let path = format!("{dir}/webhook-secret");
    std::fs::write(&path, secret.trim())?;
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o600))?;
    Ok(())
}

/// Probe the review loop's wiring: a signed POST of an event the gateway has no route for,
/// so it answers without starting anything. Transport and signature are what's tested.
pub(crate) fn review_test_ping() -> Result<()> {
    let body = r#"{"event_type":"review_test"}"#;
    hermes_post(
        &hermes_webhook_url(),
        &hermes_webhook_secret()?,
        body.to_owned(),
    )
}

/// The signed POST itself, so tests can point it at their own listener.
pub(crate) fn hermes_post(url: &str, secret: &str, body: String) -> Result<()> {
    let mut mac = hmac::Hmac::<Sha256>::new_from_slice(secret.as_bytes())?;
    mac.update(body.as_bytes());
    let signature: String = (mac.finalize().into_bytes().iter())
        .map(|byte| format!("{byte:02x}"))
        .collect();
    let response = runtime().block_on(async {
        let client = but_http::client_builder()?
            .timeout(std::time::Duration::from_secs(5))
            .build()?;
        client
            .post(url)
            .header("X-Hub-Signature-256", format!("sha256={signature}"))
            .header("Content-Type", "application/json")
            .body(body)
            .send()
            .await
    })?;
    if !response.status().is_success() {
        anyhow::bail!("Hermes didn't take the review ({})", response.status());
    }
    Ok(())
}

#[cfg(test)]
mod github_repo_tests {
    use super::github_repo;

    #[test]
    fn reads_the_remote_shapes() {
        assert_eq!(
            github_repo("git@github.com:acme/widgets.git"),
            Some(("acme".into(), "widgets".into()))
        );
        assert_eq!(
            github_repo("https://github.com/acme/widgets.git"),
            Some(("acme".into(), "widgets".into()))
        );
        assert_eq!(
            github_repo("ssh://git@github.com/acme/widgets"),
            Some(("acme".into(), "widgets".into()))
        );
    }

    #[test]
    fn refuses_what_isnt_github() {
        assert_eq!(github_repo("git@gitlab.com:acme/widgets.git"), None);
        assert_eq!(github_repo("https://github.com/acme"), None);
        assert_eq!(github_repo("/srv/repo"), None);
    }
}

/// One review comment, pinned by a note to the commit the diff is of. Agents read these
/// from the repo with plain `git notes`, so what's said here is said to them too.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ReviewComment {
    /// The file the comment is on, as git's paths write it.
    pub file: String,
    /// What the comment says.
    pub text: String,
    /// Who said it: "Jean (via Hermes)" when it came through the chat.
    pub author: String,
    /// Seconds since the epoch.
    pub at: i64,
    /// Where in the file: the first line the comment speaks of, on the new side, the old
    /// side's number for a hunk that only removes. None pins the file whole.
    #[serde(default)]
    pub line: Option<u32>,
    /// The last line of the range, the same line when it's one line, matching `line`'s side.
    #[serde(default)]
    pub end: Option<u32>,
    /// The hunk of the file's diff the comment is on, counted from its first.
    #[serde(default)]
    pub hunk: Option<u32>,
    /// Whether the comment's been dealt with, as the review marks it.
    #[serde(default)]
    pub resolved: bool,
    /// The comment this answers, by its place in the note, when it's a reply.
    #[serde(default)]
    pub reply_to: Option<usize>,
}

/// The ref the review comments live on: the UI and everything outside it read the same one.
pub const REVIEW_NOTES_REF: &str = "refs/notes/but-review";

impl ReviewComment {
    /// A comment that speaks of its file whole: the anchors stay unset, as only a hunk's
    /// comment names lines.
    pub fn bare(file: &str, text: &str, author: &str, at: i64) -> Self {
        Self {
            file: file.to_owned(),
            text: text.to_owned(),
            author: author.to_owned(),
            at,
            line: None,
            end: None,
            hunk: None,
            resolved: false,
            reply_to: None,
        }
    }
}

/// The review comments pinned to `sha`, as its note's JSON; none where there's no note.
pub fn review_notes(path: &Path, sha: &str) -> Vec<ReviewComment> {
    let Some(repo) = git2::Repository::open(path).ok() else {
        return Vec::new();
    };
    let Ok(oid) = git2::Oid::from_str(sha) else {
        return Vec::new();
    };
    let Ok(note) = repo.find_note(Some(REVIEW_NOTES_REF), oid) else {
        return Vec::new();
    };
    let Ok(text) = note.message() else {
        return Vec::new();
    };
    serde_json::from_str(text).unwrap_or_default()
}

/// Pin `comment` to `sha`'s note, keeping what's there: read, append, rewrite. Nothing in
/// the branch's history moves — notes are commits of their own ref.
pub fn add_review_note(path: &Path, sha: &str, comment: ReviewComment) -> Result<()> {
    let mut repo = git2::Repository::open(path)?;
    let oid = git2::Oid::from_str(sha).context("The comment's anchor isn't a commit id")?;
    let mut list: Vec<ReviewComment> = review_notes(path, sha);
    list.push(comment);
    write_note(&mut repo, oid, &list)
}

/// Rewrite `sha`'s note with `comments`, as every change to the note goes through.
fn write_note(
    repo: &mut git2::Repository,
    oid: git2::Oid,
    comments: &[ReviewComment],
) -> Result<()> {
    let sig = git2::Signature::now("GitButler", "gitbutler@gitbutler.com")?;
    repo.note(
        &sig,
        &sig,
        Some(REVIEW_NOTES_REF),
        oid,
        &serde_json::to_string(comments)?,
        true,
    )?;
    Ok(())
}

/// One comment — the `file`, its first `line`, said `at` — carried to another tip, as
/// a fix pass's move leaves nothing behind on the branch it started from.
pub fn carry_review_notes(path: &Path, from: &str, to: &str) -> Result<usize> {
    let previous = review_notes(path, from);
    if previous.is_empty() {
        return Ok(0);
    }
    // What the new tip already carries: a fix pass that re-pinned (and resolved) its
    // notes must not see them doubled.
    let current = review_notes(path, to);
    let pinned: std::collections::HashSet<(String, Option<u32>, &str)> = current
        .iter()
        .map(|note| (note.file.clone(), note.line, note.text.as_str()))
        .collect();
    let moved = map_file_lines(path, from, to);
    let mut carried = 0;
    for mut note in previous.into_iter().filter(|note| !note.resolved) {
        if pinned.contains(&(note.file.clone(), note.line, note.text.as_str())) {
            continue;
        }
        let map = moved.get(&note.file);
        note.line = match (map, note.line) {
            (Some(map), Some(line)) => Some(map.old_to_new(line)),
            _ => note.line,
        };
        note.end = match (map, note.end) {
            (Some(map), Some(end)) => Some(map.old_to_new(end)),
            _ => note.end,
        };
        // Replies are pinned to their parent's index in the old tip's list, which the
        // carry scrambles — a dangling reply renders standalone, so they travel as one.
        note.reply_to = None;
        add_review_note(path, to, note)?;
        carried += 1;
    }
    Ok(carried)
}

/// What an agent pass changed between the tip it started from and the tip it left:
/// the commits it made and the diff's size. Zero commits means the agent reviewed
/// in place and wrote nothing.
pub struct PassSummary {
    pub commits: usize,
    pub files: usize,
    pub insertions: usize,
    pub deletions: usize,
}

/// The short name and tip of every local branch head, read straight from the
/// repository. The Reviews page's poller compares this against what it last
/// loaded: a pass's commits (or Jean's own) move a ref without touching the
/// app, and this is the cheap way to notice before paying for a full listing.
pub fn head_tips(path: &Path) -> Result<std::collections::HashMap<String, String>> {
    let repo = git2::Repository::open(path)?;
    let mut heads = std::collections::HashMap::new();
    for branch in repo.branches(Some(git2::BranchType::Local))? {
        let (branch, _) = branch?;
        if let Some(commit) = branch.get().target() {
            heads.insert(branch.name()?.to_string(), commit.to_string());
        }
    }
    Ok(heads)
}

pub fn pass_summary(path: &Path, from: &str, to: &str) -> Result<PassSummary> {
    let repo = git2::Repository::open(path)?;
    let from_oid = git2::Oid::from_str(from)?;
    let from_commit = repo.find_commit(from_oid);
    let from_tree = from_commit
        .as_ref()
        .ok()
        .and_then(|commit| commit.tree().ok());
    let to_commit = repo.find_commit(git2::Oid::from_str(to)?)?;
    // Every commit the walk reaches before the pass's base is the agent's work.
    let mut commits = 0usize;
    if from_commit.is_ok() {
        let mut revwalk = repo.revwalk()?;
        revwalk.push(to_commit.id())?;
        for oid in revwalk {
            if oid? == from_oid {
                break;
            }
            commits += 1;
        }
    }
    let diff = repo.diff_tree_to_tree(from_tree.as_ref(), Some(&to_commit.tree()?), None)?;
    let stats = diff.stats()?;
    Ok(PassSummary {
        commits,
        files: stats.files_changed(),
        insertions: stats.insertions(),
        deletions: stats.deletions(),
    })
}

/// How a file's old-tip line numbers land in its new-tip content: context lines map
/// exactly, lines an edit changed clamp inside the edit's new range, and everything
/// after an edit rides the edit's shift. Files the two tips don't differ on are absent
/// — their numbers just stand.
struct LineMap {
    hunks: Vec<(u32, u32, u32, u32)>,
    context: std::collections::HashMap<u32, u32>,
}

impl LineMap {
    fn old_to_new(&self, line: u32) -> u32 {
        let mut shift = 0i64;
        for (old_start, old_lines, new_start, new_lines) in &self.hunks {
            if line < *old_start {
                return (shift + i64::from(line)).max(0) as u32;
            }
            if line < old_start.saturating_add(*old_lines) {
                if let Some(new) = self.context.get(&line) {
                    return *new;
                }
                // A line the edit consumed: pin it inside where the edit's lines went,
                // or just above an edit that left nothing.
                return if *new_lines == 0 {
                    new_start.saturating_sub(1)
                } else {
                    new_start
                        .saturating_add(line - *old_start)
                        .min(new_start.saturating_add(new_lines - 1))
                };
            }
            shift += i64::from(new_start + new_lines) - i64::from(old_start + old_lines);
        }
        (shift + i64::from(line)).max(0) as u32
    }
}

/// The line maps for every file the two tips differ on, as the carry needs them.
fn map_file_lines(path: &Path, from: &str, to: &str) -> std::collections::HashMap<String, LineMap> {
    let maps: std::cell::RefCell<std::collections::HashMap<String, LineMap>> =
        std::cell::RefCell::new(std::collections::HashMap::new());
    let Ok(repo) = git2::Repository::open(path) else {
        return maps.into_inner();
    };
    let tree = |id: &str| -> Option<git2::Tree<'_>> {
        repo.revparse_single(id)
            .and_then(|object| object.peel_to_tree())
            .ok()
    };
    let (Some(from_tree), Some(to_tree)) = (tree(from), tree(to)) else {
        return maps.into_inner();
    };
    let Ok(diff) = repo.diff_tree_to_tree(Some(&from_tree), Some(&to_tree), None) else {
        return maps.into_inner();
    };
    // The callbacks share the maps being built; the file of the moment rides along.
    let current: std::cell::RefCell<String> = std::cell::RefCell::new(String::new());
    diff.foreach(
        &mut |delta, _| {
            let file = delta
                .new_file()
                .path()
                .map(|path| path.to_string_lossy().into_owned())
                .unwrap_or_default();
            *current.borrow_mut() = file.clone();
            maps.borrow_mut().entry(file).or_insert_with(|| LineMap {
                hunks: Vec::new(),
                context: std::collections::HashMap::new(),
            });
            true
        },
        None,
        Some(&mut |_, hunk: git2::DiffHunk<'_>| {
            if let Some(map) = maps.borrow_mut().get_mut(current.borrow().as_str()) {
                map.hunks.push((
                    hunk.old_start(),
                    hunk.old_lines(),
                    hunk.new_start(),
                    hunk.new_lines(),
                ));
            }
            true
        }),
        Some(&mut |_, _, line: git2::DiffLine<'_>| {
            if line.origin() == ' '
                && let (Some(old), Some(new)) = (line.old_lineno(), line.new_lineno())
                && let Some(map) = maps.borrow_mut().get_mut(current.borrow().as_str())
            {
                map.context.insert(old, new);
            }
            true
        }),
    )
    .ok();
    maps.into_inner()
}

/// One line of plain text, as a markdown list item needs it: what another client wrote
/// with newlines or a leading marker stays one line of this item, not new ones.
fn one_line(text: &str) -> String {
    let flat = text.split_whitespace().collect::<Vec<_>>().join(" ");
    if flat.starts_with('-') || flat.starts_with('[') {
        format!("\\{flat}")
    } else {
        flat
    }
}

/// The review as markdown, for pasting it anywhere: checkboxes say what's dealt with, a
/// range says where, and a reply sits under what it answers, indented. A reply whose
/// parent is gone, or that answers another reply, stands on its own, marked — nothing
/// said is lost to a shifted index.
pub fn review_markdown(comments: &[ReviewComment]) -> String {
    let where_ = |comment: &ReviewComment| match (comment.line, comment.end) {
        (Some(line), Some(end)) if end > line => format!(":{line}-{end}"),
        (Some(line), _) => format!(":{line}"),
        _ => String::new(),
    };
    let item = |comment: &ReviewComment| {
        let mark = if comment.resolved { "x" } else { " " };
        format!(
            "- [{}] `{}{}` {} — {}",
            mark,
            comment.file,
            where_(comment),
            one_line(&comment.text),
            comment.author
        )
    };
    let mut lines = Vec::new();
    for (at, comment) in comments.iter().enumerate() {
        let parent = comment
            .reply_to
            .and_then(|ix| comments.get(ix))
            .filter(|parent| parent.reply_to.is_none());
        if parent.is_some() {
            continue;
        }
        let mut line = item(comment);
        if comment.reply_to.is_some() {
            line = format!("↩ {line}");
        }
        lines.push(line);
        for reply in comments.iter() {
            if reply.reply_to == Some(at) {
                lines.push(format!("  - {} — {}", one_line(&reply.text), reply.author));
            }
        }
    }
    lines.join("\n")
}

/// Mark the comments on `file` resolved or not, as `resolve` says, rewriting the note in
/// place. Says how many it touched, none when the file has no comments.
pub fn resolve_review_notes(path: &Path, sha: &str, file: &str, resolve: bool) -> Result<usize> {
    let mut repo = git2::Repository::open(path)?;
    let oid = git2::Oid::from_str(sha)?;
    let mut comments = review_notes(path, sha);
    let mut touched = 0;
    for comment in &mut comments {
        if comment.file == file && comment.resolved != resolve {
            comment.resolved = resolve;
            touched += 1;
        }
    }
    if touched > 0 {
        write_note(&mut repo, oid, &comments)?;
    }
    Ok(touched)
}

/// Mark the one comment — the `file`, its first `line`, said `at` — resolved or not, as
/// `resolve` says, rewriting the note in place. Says how many it touched, none when no
/// comment matches, as when the note was rewritten since.
pub fn resolve_review_note(
    path: &Path,
    sha: &str,
    file: &str,
    line: Option<u32>,
    at: i64,
    resolve: bool,
) -> Result<usize> {
    let mut repo = git2::Repository::open(path)?;
    let oid = git2::Oid::from_str(sha)?;
    let mut comments = review_notes(path, sha);
    let mut touched = 0;
    for comment in &mut comments {
        if comment.file == file && comment.line == line && comment.at == at {
            if comment.resolved != resolve {
                comment.resolved = resolve;
                touched += 1;
            }
            break;
        }
    }
    if touched > 0 {
        write_note(&mut repo, oid, &comments)?;
    }
    Ok(touched)
}

/// The commit `branch` names, as the sha a note pins to.
pub fn branch_tip(path: &Path, branch: &FullName) -> Option<String> {
    let repo = git2::Repository::open(path).ok()?;
    let name = branch.as_bstr().to_str().ok()?;
    let reference = repo.find_reference(name).ok()?;
    Some(reference.peel_to_commit().ok()?.id().to_string())
}

/// Where git's own checkout is, as the sha to pin to when no branch is selected.
pub fn head_commit(path: &Path) -> Option<String> {
    let repo = git2::Repository::open(path).ok()?;
    Some(repo.head().ok()?.peel_to_commit().ok()?.id().to_string())
}

#[cfg(test)]
mod review_note_tests {
    use super::{
        ReviewComment, Sha256, add_review_note, carry_review_notes, head_tips, hermes_fix_to,
        hermes_post, pass_summary, resolve_review_notes, review_markdown, review_notes,
    };

    /// A comment as the prompt writes it, with what the caller names.
    fn said(file: &str, text: &str, at: i64) -> ReviewComment {
        ReviewComment::bare(file, text, "Jean", at)
    }

    /// A scratch repo for the notes to live in, as std temp dirs are good enough for.
    fn scratch_repo(tag: &str) -> (std::path::PathBuf, String) {
        let dir = std::env::temp_dir().join(format!("but-review-{}-{tag}", std::process::id()));
        std::fs::remove_dir_all(&dir).ok();
        std::fs::create_dir_all(&dir).unwrap();
        let repo = git2::Repository::init(&dir).unwrap();
        let sig = git2::Signature::now("t", "t@t").unwrap();
        let tree_id = repo.index().unwrap().write_tree().unwrap();
        let tree = repo.find_tree(tree_id).unwrap();
        let parent = repo
            .commit(Some("HEAD"), &sig, &sig, "root", &tree, &[])
            .unwrap();
        (dir, parent.to_string())
    }

    #[test]
    fn pins_and_keeps_comments() {
        let (dir, sha) = scratch_repo("pins");
        assert!(review_notes(&dir, &sha).is_empty());
        add_review_note(&dir, &sha, said("app.py", "use the helper", 1_000)).unwrap();
        add_review_note(&dir, &sha, said("app.py", "and a test", 2_000)).unwrap();
        let notes = review_notes(&dir, &sha);
        assert_eq!(notes.len(), 2);
        assert_eq!(notes[0].text, "use the helper");
        assert_eq!(notes[1].author, "Jean");
        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn nothing_where_there_is_no_note() {
        let (dir, sha) = scratch_repo("empty");
        assert!(review_notes(&dir, &sha).is_empty());
        // An id nothing is pinned to, and not a commit id at all.
        assert!(review_notes(&dir, "0000000000000000000000000000000000000000").is_empty());
        assert!(review_notes(&dir, "not-a-sha").is_empty());
        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn resolves_one_files_comments_and_reopens_them() {
        let (dir, sha) = scratch_repo("resolve");
        let mut wide = said("app.py", "use the helper", 1_000);
        wide.line = Some(12);
        wide.end = Some(15);
        wide.hunk = Some(1);
        add_review_note(&dir, &sha, wide).unwrap();
        add_review_note(&dir, &sha, said("lib.rs", "name it shorter", 2_000)).unwrap();
        assert_eq!(resolve_review_notes(&dir, &sha, "app.py", true).unwrap(), 1);
        let notes = review_notes(&dir, &sha);
        assert!(notes[0].resolved);
        assert!(!notes[1].resolved);
        // Resolving again touches nothing, reopening flips it back.
        assert_eq!(resolve_review_notes(&dir, &sha, "app.py", true).unwrap(), 0);
        assert_eq!(
            resolve_review_notes(&dir, &sha, "app.py", false).unwrap(),
            1
        );
        assert!(!review_notes(&dir, &sha)[0].resolved);
        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn hermes_post_signs_and_sends_the_event() {
        use std::io::{Read, Write};
        use std::net::TcpListener;
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
        let port = listener.local_addr().expect("addr").port();
        let served = std::thread::spawn(move || {
            let (mut stream, _) = listener.accept().expect("accept");
            let mut buf = [0u8; 4096];
            let read = stream.read(&mut buf).expect("read");
            let request = String::from_utf8_lossy(&buf[..read]).into_owned();
            stream
                .write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n")
                .expect("write");
            request
        });
        let body = serde_json::json!({
            "event_type": "review_start",
            "repo": "demo/demo",
            "branch": "feature-shout",
            "tip": "abc123",
            "count": 4,
            "open": 2,
        })
        .to_string();
        hermes_post(
            &format!("http://127.0.0.1:{port}/webhooks/test"),
            "test-secret",
            body,
        )
        .expect("post");
        let request = served.join().expect("serve");
        let (head, payload) = request.split_once("\r\n\r\n").expect("split");
        assert!(head.contains("POST /webhooks/test"));
        assert!(
            head.contains("x-hub-signature-256: sha256=")
                || head.contains("X-Hub-Signature-256: sha256=")
        );
        let sent: serde_json::Value = serde_json::from_str(payload.trim()).expect("json");
        assert_eq!(sent["event_type"], "review_start");
        assert_eq!(sent["repo"], "demo/demo");
        // The signature matches what a gateway computing HMAC over the body expects.
        use hmac::Mac;
        let mut mac = hmac::Hmac::<Sha256>::new_from_slice(b"test-secret").expect("mac");
        mac.update(payload.trim().as_bytes());
        let want: String = (mac.finalize().into_bytes().iter())
            .map(|byte| format!("{byte:02x}"))
            .collect();
        let sig_line = head
            .lines()
            .find(|line| line.to_ascii_lowercase().contains("x-hub-signature-256"))
            .expect("signature header");
        let got = sig_line.split("sha256=").nth(1).expect("hex").trim();
        assert_eq!(got, want, "the gateway must accept this signature");
    }

    /// A commit on top of `parent` with the working tree's files, the way a fix pass
    /// or a hand edit makes the next tip.
    fn commit_on(tag_dir: &std::path::Path, parent: &str, message: &str) -> String {
        let mut repo = git2::Repository::open(tag_dir).unwrap();
        let mut index = repo.index().unwrap();
        index
            .add_all(["*"], git2::IndexAddOption::DEFAULT, None)
            .unwrap();
        index.write().unwrap();
        let tree_id = index.write_tree().unwrap();
        let tree = repo.find_tree(tree_id).unwrap();
        let sig = git2::Signature::now("t", "t@t").unwrap();
        let parent = repo
            .find_commit(git2::Oid::from_str(parent).unwrap())
            .unwrap();
        repo.commit(Some("HEAD"), &sig, &sig, message, &tree, &[&parent])
            .unwrap()
            .to_string()
    }

    #[test]
    fn head_tips_tracks_a_moved_tip() {
        let (dir, base) = scratch_repo("heads");
        let app = dir.join("app.py");
        std::fs::write(&app, "def shout():\n    print(\"HEY\")\n").unwrap();
        let first = commit_on(&dir, &base, "feature");
        let heads = head_tips(&dir).unwrap();
        assert!(heads.values().any(|tip| tip == &first));
        std::fs::write(&app, "def shout():\n    print(\"HEY HEY\")\n").unwrap();
        let second = commit_on(&dir, &first, "moved");
        let heads = head_tips(&dir).unwrap();
        // The map reads the repository as it is now, not as it stood.
        assert!(heads.values().any(|tip| tip == &second));
        assert!(!heads.values().any(|tip| tip == &first));
    }

    #[test]
    fn pass_summary_counts_what_the_pass_changed() {
        let (dir, base) = scratch_repo("pass");
        let app = dir.join("app.py");
        std::fs::write(&app, "def shout():\n    print(\"HEY\")\n").unwrap();
        let before = commit_on(&dir, &base, "feature");
        std::fs::write(
            &app,
            "def shout():\n    print(\"HEY HEY\")\n\n\ndef extra():\n    return 42\n",
        )
        .unwrap();
        let after = commit_on(&dir, &before, "fix");
        let summary = pass_summary(&dir, &before, &after).unwrap();
        assert_eq!(summary.commits, 1);
        assert_eq!(summary.files, 1);
        assert_eq!(summary.insertions, 5);
        assert_eq!(summary.deletions, 1);
        // Nothing between a tip and itself: the pass changed nothing.
        let quiet = pass_summary(&dir, &after, &after).unwrap();
        assert_eq!(quiet.commits, 0);
        assert_eq!(quiet.files, 0);
    }

    #[test]
    fn carry_moves_open_comments_to_the_new_tip() {
        let (dir, base) = scratch_repo("carry");
        let app = dir.join("app.py");
        std::fs::write(
            &app,
            "def shout():\n    print(\"HEY\")\n\ndef extra():\n    return 42\n",
        )
        .unwrap();
        let old_tip = commit_on(&dir, &base, "feature");
        let mut shifted = said("app.py", "extra needs a docstring", 3_000);
        shifted.line = Some(4);
        shifted.end = Some(5);
        let mut fixed = said("app.py", "say why the bangs", 2_000);
        fixed.line = Some(2);
        fixed.resolved = true;
        let other = said("plan.md", "expand the plan", 4_000);
        add_review_note(&dir, &old_tip, shifted).unwrap();
        add_review_note(&dir, &old_tip, fixed).unwrap();
        add_review_note(&dir, &old_tip, other).unwrap();
        // The fix edits above the comment and appends below: old line 4 sits in the
        // hunk, lines after it shift by the two added ones.
        std::fs::write(&app, "def shout():\n    print(\"HEY\")\n\ndef extra():\n    \"\"\"Extra.\"\"\"\n    return 42\n\ndef extra():\n    pass\n").unwrap();
        let new_tip = commit_on(&dir, &old_tip, "fix");
        assert!(review_notes(&dir, &new_tip).is_empty());
        assert_eq!(carry_review_notes(&dir, &old_tip, &new_tip).unwrap(), 2);
        let notes = review_notes(&dir, &new_tip);
        let docstring = notes
            .iter()
            .find(|note| note.text == "extra needs a docstring")
            .expect("carried");
        assert_eq!(docstring.line, Some(4));
        // `return 42` sat below the docstring the fix inserted: the end rode the shift,
        // and the comment still covers exactly the def and its return.
        assert_eq!(docstring.end, Some(6));
        let plan = notes
            .iter()
            .find(|note| note.text == "expand the plan")
            .expect("carried");
        assert_eq!(plan.line, None);
        assert!(
            notes.iter().all(|note| note.text != "say why the bangs"),
            "resolved stays behind"
        );
        // Carrying again adds nothing: the new tip has them now.
        assert_eq!(carry_review_notes(&dir, &old_tip, &new_tip).unwrap(), 0);
        // The old tip's notes stand, history untouched.
        assert_eq!(review_notes(&dir, &old_tip).len(), 3);
        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn carry_maps_lines_through_an_edit_above() {
        let (dir, base) = scratch_repo("carry-shift");
        let app = dir.join("app.py");
        std::fs::write(&app, "one\ntwo\nthree\nfour\nfive\n").unwrap();
        let old_tip = commit_on(&dir, &base, "feature");
        let mut note = said("app.py", "four reads odd", 1_000);
        note.line = Some(4);
        add_review_note(&dir, &old_tip, note).unwrap();
        // Two lines land above `four`: it was line 4, now it's line 6.
        std::fs::write(&app, "one\ntwo\n\nnew\nlines\nfour\nfive\n").unwrap();
        let new_tip = commit_on(&dir, &old_tip, "fix");
        assert_eq!(carry_review_notes(&dir, &old_tip, &new_tip).unwrap(), 1);
        let carried = review_notes(&dir, &new_tip);
        assert_eq!(carried[0].line, Some(6), "the comment rides the shift");
        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn hermes_fix_sends_the_open_issues() {
        use std::io::{Read, Write};
        use std::net::TcpListener;
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
        let port = listener.local_addr().expect("addr").port();
        let served = std::thread::spawn(move || {
            let (mut stream, _) = listener.accept().expect("accept");
            let mut buf = [0u8; 4096];
            let read = stream.read(&mut buf).expect("read");
            let request = String::from_utf8_lossy(&buf[..read]).into_owned();
            stream
                .write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n")
                .expect("write");
            request
        });
        let (dir, _tip) = scratch_repo("fix");
        let mut note = said("app.py", "extra() needs a docstring", 2_000);
        note.line = Some(8);
        hermes_fix_to(
            &format!("http://127.0.0.1:{port}/webhooks/test"),
            "test-secret",
            &dir,
            "feature-shout",
            "abc123",
            &[note],
        )
        .expect("post");
        let request = served.join().expect("serve");
        let (head, payload) = request.split_once("\r\n\r\n").expect("split");
        assert!(head.contains("POST /webhooks/test"));
        let sent: serde_json::Value = serde_json::from_str(payload.trim()).expect("json");
        assert_eq!(sent["event_type"], "review_fix");
        assert_eq!(sent["branch"], "feature-shout");
        assert_eq!(sent["open"], 1);
        let listed = sent["issues"].as_str().expect("issues listed");
        assert!(listed.contains("app.py · line 8 — extra() needs a docstring"));
        // The signature matches what a gateway computing HMAC over the body expects.
        use hmac::Mac;
        let mut mac = hmac::Hmac::<Sha256>::new_from_slice(b"test-secret").expect("mac");
        mac.update(payload.trim().as_bytes());
        let want: String = (mac.finalize().into_bytes().iter())
            .map(|byte| format!("{byte:02x}"))
            .collect();
        let sig_line = head
            .lines()
            .find(|line| line.to_ascii_lowercase().contains("x-hub-signature-256"))
            .expect("signature header");
        let got = sig_line.split("sha256=").nth(1).expect("hex").trim();
        assert_eq!(got, want, "the gateway must accept this signature");
        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn markdown_keeps_dangling_replies_and_stays_one_line() {
        // A reply naming an entry that's gone stands on its own, marked.
        let mut orphan = said("app.py", "this one lost its parent", 1_000);
        orphan.reply_to = Some(9);
        // Another writer's multi-line text stays one list item, its leading marker escaped.
        let mut loud = said("lib.rs", "- starts like a list item\nsecond line", 2_000);
        loud.resolved = true;
        let markdown = review_markdown(&[orphan, loud]);
        assert_eq!(
            markdown,
            "↩ - [ ] `app.py` this one lost its parent — Jean\n- [x] `lib.rs` \\- starts like a list item second line — Jean"
        );
    }

    #[test]
    fn markdown_shows_ranges_resolved_and_replies() {
        let mut wide = said("app.py", "use the helper", 1_000);
        wide.line = Some(12);
        wide.end = Some(15);
        let mut reply = said("app.py", "it is the helper", 2_000);
        reply.reply_to = Some(0);
        let mut done = said("lib.rs", "name it shorter", 3_000);
        done.resolved = true;
        let markdown = review_markdown(&[wide, reply, done]);
        assert_eq!(
            markdown,
            "- [ ] `app.py:12-15` use the helper — Jean\n  - it is the helper — Jean\n- [x] `lib.rs` name it shorter — Jean"
        );
        // A file-whole comment carries no range.
        let markdown = review_markdown(&[said("app.py", "the width feels off", 4_000)]);
        assert_eq!(markdown, "- [ ] `app.py` the width feels off — Jean");
    }
}

/// How merging `branch` into what's checked out went.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum MergeOutcome {
    /// Its commits are in the checked-out branch already, so nothing ran.
    UpToDate,
    /// The merge went through, and a merge commit was made.
    Merged,
    /// It stopped for decisions, as a terminal `git merge` leaves the repo, which the
    /// review takes from there.
    Conflicted,
}

/// Merge `branch` into the checked-out branch, leaving the repo as `git merge` would: the
/// same state a terminal merge leaves, which the app already reviews where that stops
/// conflicted. Outside GitButler's snapshots, as a terminal merge is, so undo doesn't
/// cover it.
pub fn merge_branch_into_head(path: &Path, branch: &FullName) -> Result<MergeOutcome> {
    // Its own handle: this runs outside GitButler's gix plumbing, as a terminal merge would.
    let repo = git2::Repository::open(path)?;
    let git_dir = repo.path().to_owned();
    if git_dir.join("MERGE_HEAD").exists() {
        anyhow::bail!("A merge is already under way");
    }
    let head = repo.head().ok().context("Nothing is checked out")?;
    if !head.is_branch() {
        anyhow::bail!("A branch must be checked out to merge into");
    }
    let head_name = head
        .shorthand()
        .context("The checked-out branch has no name")?
        .to_owned();
    let full = branch
        .as_bstr()
        .to_str()
        .context("The branch name isn't UTF-8")?
        .to_owned();
    let short = full.strip_prefix("refs/heads/").unwrap_or(&full).to_owned();
    if short == head_name {
        anyhow::bail!("{short} is what's checked out");
    }
    // git refuses to merge over changes, and so does this.
    let statuses = repo.statuses(None)?;
    if (statuses.iter()).any(|entry| {
        let status = entry.status();
        !(status.is_wt_new() || status.is_ignored())
    }) {
        anyhow::bail!("Commit or stash your changes before merging");
    }
    let branch_ref = repo
        .find_branch(short.as_str(), git2::BranchType::Local)
        .ok()
        .context("The branch isn't local")?
        .into_reference();
    let theirs = repo.reference_to_annotated_commit(&branch_ref)?;
    let analysis = repo.merge_analysis(&[&theirs])?.0;
    if analysis.is_up_to_date() {
        return Ok(MergeOutcome::UpToDate);
    }
    let head_name_ref = format!("refs/heads/{head_name}");
    if analysis.is_fast_forward() {
        repo.reference(&head_name_ref, theirs.id(), true, "merge: fast-forward")?;
        repo.set_head(&head_name_ref)?;
        repo.checkout_head(Some(git2::build::CheckoutBuilder::new().force()))?;
        return Ok(MergeOutcome::Merged);
    }
    let mut checkout = git2::build::CheckoutBuilder::new();
    checkout.conflict_style_merge(true).allow_conflicts(true);
    repo.merge(
        &[&theirs],
        Some(&mut git2::MergeOptions::new()),
        Some(&mut checkout),
    )?;
    if repo.index()?.has_conflicts() {
        std::fs::write(git_dir.join("MERGE_HEAD"), format!("{}\n", theirs.id()))?;
        std::fs::write(
            git_dir.join("MERGE_MSG"),
            format!("Merge branch '{short}'\n"),
        )?;
        Ok(MergeOutcome::Conflicted)
    } else {
        let mut index = repo.index()?;
        index.write()?;
        let tree = repo.find_tree(index.write_tree()?)?;
        let sig = repo
            .signature()
            .or_else(|_| git2::Signature::now("GitButler", "gitbutler@gitbutler.com"))?;
        let head_commit = repo.find_commit(head.peel_to_commit()?.id())?;
        let theirs_commit = repo.find_commit(theirs.id())?;
        repo.commit(
            Some("HEAD"),
            &sig,
            &sig,
            &format!("Merge branch '{short}'"),
            &tree,
            &[&head_commit, &theirs_commit],
        )?;
        repo.checkout_head(Some(git2::build::CheckoutBuilder::new().force()))?;
        Ok(MergeOutcome::Merged)
    }
}

/// Uncommitted files read before, shown again rather than read: reading them is most of a
/// load, and an operation that changes only commits and branches leaves them as they are.
#[derive(Default)]
pub struct Kept {
    /// The main checkout's, with the tree of its `HEAD` they were read against.
    pub main: Option<(Vec<FileChange>, Option<gix::ObjectId>)>,
    /// Linked worktrees' by name.
    pub linked: HashMap<bstr::BString, KeptWorktree>,
}

/// A linked worktree's uncommitted files as shown, and the tree of its `HEAD` they were read
/// against.
pub type KeptWorktree = (Vec<FileChange>, Option<gix::ObjectId>);

impl Kept {
    /// What `shown` has, but for the main checkout's files with `main` and the `linked`
    /// worktrees' files, which are read again. A checkout's files are read again too when
    /// its `HEAD` has another tree by now: an operation on commits writes a checkout's
    /// files only where it changes that tree, so the rest stay as they were.
    pub fn from(shown: &Workspace, main: bool, linked: &HashSet<bstr::BString>) -> Self {
        Self {
            main: (!main).then(|| (shown.uncommitted.clone(), shown.tree)),
            linked: (shown.worktrees.iter())
                .filter(|worktree| !linked.contains(&worktree.name))
                .map(|w| (w.name.clone(), (w.uncommitted.clone(), w.tree)))
                .collect(),
        }
    }
}

/// The tree of `repo`'s `HEAD`, which its uncommitted files are read against.
fn head_tree(repo: &gix::Repository) -> Option<gix::ObjectId> {
    repo.head_tree_id().ok().map(|id| id.detach())
}

/// The project's workspace, with the uncommitted files `kept` doesn't have read from disk.
pub fn load_workspace(path: &Path, kept: Kept) -> Result<Workspace> {
    let started = std::time::Instant::now();
    let ctx = open(path)?;
    let Kept { main, mut linked } = kept;
    let repo = ctx.repo.get()?.clone();
    let head = repo.head_name()?;
    let remoteless = repo.remote_names().is_empty();
    let managed =
        (head.as_ref()).is_some_and(|name| name.as_bstr() == but_core::WORKSPACE_REF_NAME);
    let tree = head_tree(&repo);
    let git_operation = git_operation(&repo);
    let oplog_at_start = history::oplog_head(&ctx);
    // The uncommitted files and the refs are read beside the workspace's graph, which takes
    // longest, rather than before it: on a large repository, cold from disk, they take
    // hundreds of milliseconds.
    let (side, view) = std::thread::scope(|scope| -> Result<_> {
        let side = std::thread::Builder::new()
            .stack_size(16 << 20)
            .spawn_scoped(scope, move || -> Result<_> {
                let files = match main {
                    Some((files, read_against)) if read_against == tree => files,
                    Some((files, _)) => worktree_files(&repo, &files)?,
                    None => worktree_files(&repo, &[])?,
                };
                let next_branch = but_core::branch::unique_canned_refname(&repo).ok();
                Ok((files, refs_fingerprint(&repo)?, next_branch))
            })?;
        // While a commit is being edited, its files are all there is to show.
        let view = match edit::editing(&ctx)? {
            Some(editing) => Err(editing),
            None => Ok(but_api::legacy::workspace::head_info(&ctx)?),
        };
        let side = side
            .join()
            .map_err(|_| anyhow::anyhow!("reading the uncommitted files panicked"))?;
        Ok((side?, view))
    })?;
    let (uncommitted, refs, next_branch) = side;
    let cached = reviews::cached_reviews(&ctx);
    let checks = reviews::checks_fingerprint(&ctx);
    let info = match view {
        Ok(info) => info,
        Err(editing) => {
            return Ok(Workspace {
                uncommitted,
                tree,
                git_operation,
                refs,
                checks,
                editing: Some(editing),
                ..Default::default()
            });
        }
    };

    let mut lanes: Vec<Lane> = info
        .stacks
        .iter()
        .map(|stack| Lane {
            branches: (stack.segments.iter())
                .map(|segment| branch_from(&ctx, &cached, segment))
                .collect(),
            checkout: Checkout::Main,
            rests_on: stack.lane().rests_on.map(CommitId),
        })
        .collect();
    let unborn = ctx.repo.get()?.head()?.is_unborn();
    let meta = ctx.project_meta().ok();
    let (target, lost_target) = target(&ctx, meta.as_ref(), &info, &cached)?;
    let (worktrees, archived_worktrees) =
        worktrees::linked(&ctx, &mut linked).unwrap_or_else(|err| {
            tracing::warn!("couldn't list the linked worktrees: {err:#}");
            Default::default()
        });
    let linked_lanes: Vec<Lane> = (worktrees.iter())
        .filter_map(|worktree| {
            let lane = (info.lanes())
                .find(|lane| lane.worktree.is_some_and(|name| *name == *worktree.name))?;
            Some(Lane {
                branches: worktree_branches(&ctx, &cached, &lane, &lanes),
                checkout: Checkout::Linked(worktree.name.clone()),
                rests_on: lane.rests_on.map(CommitId),
            })
        })
        .collect();
    lanes.extend(linked_lanes);
    tracing::debug!(elapsed = ?started.elapsed(), path = %path.display(), "loaded workspace");
    let target_branch = (meta.and_then(|meta| meta.target_ref))
        .map(|name| name.as_local_full_name_ref().to_owned());
    // The oplog records a snapshot against the target, so without one set it records none.
    // One whose upstream went, or isn't there yet, still records, against its stored commit.
    let unrecorded = head.is_none() || tree.is_none() || target_branch.is_none();
    let mut workspace = Workspace {
        target,
        lost_target,
        forge: reviews::forge_name(&ctx).map(reviews::app_forge),
        lanes,
        uncommitted,
        tree,
        managed,
        target_branch,
        git_operation,
        unrecorded,
        remoteless,
        unborn,
        next_branch,
        editing: None,
        // The branches the worktrees shown have checked out, which the Branches page leaves off.
        refs: (worktrees.iter()).fold(refs, |sum, w| {
            use std::hash::{Hash as _, Hasher as _};
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            w.branch.hash(&mut hasher);
            sum ^ hasher.finish()
        }),
        reviews: 0,
        checks,
        worktrees,
        archived_worktrees,
        oplog: history::newest_entries(&ctx),
        oplog_at_start,
    };
    workspace.reviews = reviews_fingerprint(&ctx, &cached, Some(&workspace.shown_reviews()));
    // The Branches page lists every branch's pull request.
    workspace.refs ^= reviews_fingerprint(&ctx, &cached, None);
    Ok(workspace)
}

/// The target as `info` and the project's `meta` have it, with its new commits named by the
/// pull requests the forge cache has, `cached`; or the name of its upstream when that's
/// configured but gone, as when the remote deleted it.
fn target(
    ctx: &Context,
    meta: Option<&but_core::ref_metadata::ProjectMeta>,
    info: &but_workspace::RefInfo,
    cached: &HashMap<u64, but_forge::ForgeReview>,
) -> Result<(Option<Target>, Option<String>)> {
    // What's new is what the target branch's upstream has that what's checked out doesn't:
    // what a pull brings in. Without an upstream, it's what the local target branch itself
    // gained, as from merging a branch or a `git merge` into it.
    let repo = ctx.repo.get()?;
    let Some((meta, source)) = meta.and_then(|meta| Some((meta, target_source(&repo, meta)?)))
    else {
        return Ok((None, None));
    };
    let Some(tip) = ref_tip(&repo, source.as_ref()) else {
        // Its upstream went, as when the remote deleted or renamed it, unless the remote has
        // no branches at all, as a repository just made on a forge before its first push.
        let lost = remote_has_branches(&repo, source.as_ref());
        return Ok((None, lost.then(|| source.shorten().to_string())));
    };
    let target_commit = meta.resolve_target_commit(&repo)?;
    let behind =
        |scope| but_api::workspace::is_behind_target(&repo, info, scope, tip, target_commit);
    let new = new_commits(&repo, meta, tip);
    let commits_behind = new.len();
    // The longest remote name that fits, as remote names can hold slashes too.
    let branch =
        but_core::extract_remote_name_and_short_name(source.as_ref(), &repo.remote_names())
            .map_or_else(
                || source.shorten().to_string(),
                |(_, branch)| branch.to_string(),
            );
    let local = source.category() == Some(gix::refs::Category::LocalBranch);
    let untracked = (repo.remote_default_name(gix::remote::Direction::Fetch))
        .filter(|_| local)
        .filter(|remote| {
            let mut name = bstr::BString::from("refs/remotes/");
            name.extend_from_slice(remote);
            name.push(b'/');
            name.extend_from_slice(source.shorten());
            repo.find_reference(name.as_bstr()).is_ok()
        })
        .map(|remote| format!("{remote}/{}", source.shorten()));
    let target = Target {
        name: source.shorten().to_string(),
        branch,
        local,
        untracked,
        behind: first_parent_line(&repo, tip, &new).len(),
        commits_behind,
        workspace_behind: behind(but_api::workspace::UpdateScope::Workspace)?,
        worktrees_behind: behind(but_api::workspace::UpdateScope::Worktrees)?,
        incoming: match commits_behind {
            0 => Vec::new(),
            _ => upstream::incoming(ctx, cached, model::UPSTREAM_SHOWN).unwrap_or_else(|err| {
                tracing::warn!("couldn't read the target's new commits: {err:#}");
                Vec::new()
            }),
        },
    };
    Ok((Some(target), None))
}

/// The branches of a linked worktree's `lane` the workspace hasn't applied, with their pull
/// requests as the forge cache, `cached`, has them.
fn worktree_branches(
    ctx: &Context,
    cached: &HashMap<u64, but_forge::ForgeReview>,
    lane: &but_workspace::ref_info::Lane<'_>,
    stacks: &[Lane],
) -> Vec<Branch> {
    (lane.segments.iter())
        .filter_map(|segment| {
            // A detached run of commits has no ref to tell it apart by, and a branch the
            // workspace has applied is listed there.
            let ref_name = segment.ref_name()?.to_owned();
            if (stacks.iter().flat_map(|stack| &stack.branches))
                .any(|stacked| stacked.ref_name.as_ref() == Some(&ref_name))
            {
                return None;
            }
            Some(branch_from(ctx, cached, segment))
        })
        .collect()
}

/// The pull requests a workspace shows: those its branches and the target's new commits name,
/// and any from a branch it has pushed, as one just opened is before the workspace names it.
#[derive(Default)]
pub struct ShownReviews {
    numbers: HashSet<u64>,
    /// The remote branches its branches track, as `origin/feature`.
    pushed: Vec<String>,
}

impl Workspace {
    /// The pull requests it shows, which [`Workspace::reviews`] covers.
    pub fn shown_reviews(&self) -> ShownReviews {
        let branches = self.lanes.iter().flat_map(|lane| &lane.branches);
        let incoming = self.target.iter().flat_map(|target| &target.incoming);
        let named = (branches.clone().filter_map(|branch| branch.review.as_ref()))
            .chain(incoming.filter_map(|commit| commit.review.as_ref()));
        ShownReviews {
            numbers: named.map(|review| review.number).collect(),
            pushed: branches
                .filter_map(|branch| branch.remote.clone())
                .collect(),
        }
    }
}

/// A hash of the pull requests in `cached`, only those `shown` has if given, so a refresh that
/// learns of one, or of a change to one, as its description edited, has the project read them
/// again. The forge's poll leaves the others out: on a busy repository some change every
/// minute, and each would reload the project.
fn reviews_fingerprint(
    ctx: &Context,
    cached: &HashMap<u64, but_forge::ForgeReview>,
    shown: Option<&ShownReviews>,
) -> u64 {
    use std::hash::{Hash as _, Hasher as _};
    // Those it names, and any the load would attach to a remote branch one of its branches
    // tracks, as a pull request just opened for it.
    let numbers = shown.map(|shown| {
        let by_head = (ctx.db.get_cache().ok())
            .and_then(|db| but_forge::review_associations_by_head(&db, &*ctx.repo.get().ok()?).ok())
            .unwrap_or_default();
        let opened = (shown.pushed.iter()).filter_map(|tracked| by_head.get(tracked));
        (shown.numbers.iter().copied())
            .chain(opened.map(|&(number, ..)| number as u64))
            .collect::<HashSet<_>>()
    });
    let shown = |review: &&but_forge::ForgeReview| {
        (numbers.as_ref()).is_none_or(|numbers| numbers.contains(&(review.number as u64)))
    };
    // Order-free, as the map's order isn't fixed.
    cached.values().filter(shown).fold(0, |sum, review| {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        let settled = (&review.merged_at, &review.closed_at);
        // When it changed rather than its description, which can be long.
        let changed = &review.modified_at;
        let auto_merge = review.auto_merge_enabled;
        (
            review.number,
            &review.title,
            review.draft,
            auto_merge,
            settled,
            changed,
        )
            .hash(&mut hasher);
        sum ^ hasher.finish()
    })
}

/// The Git command `repo`'s checkout is stopped partway through, waiting for `--continue`.
fn git_operation(repo: &gix::Repository) -> Option<&'static str> {
    use gix::state::InProgress as P;
    repo.state().and_then(|state| match state {
        P::Rebase | P::RebaseInteractive | P::ApplyMailboxRebase => Some("git rebase"),
        P::Merge => Some("git merge"),
        P::CherryPick | P::CherryPickSequence => Some("git cherry-pick"),
        P::Revert | P::RevertSequence => Some("git revert"),
        P::ApplyMailbox => Some("git am"),
        P::Bisect => None,
    })
}

/// A hash of every local and remote branch's name and tip.
fn refs_fingerprint(repo: &gix::Repository) -> Result<u64> {
    use std::hash::{Hash as _, Hasher as _};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    let refs = repo.references()?;
    // A ref gix can't read, like an empty file left by a crashed fetch, is skipped as the
    // graph skips it.
    for reference in (refs.local_branches()?.chain(refs.remote_branches()?)).filter_map(Result::ok)
    {
        reference.name().as_bstr().hash(&mut hasher);
        reference
            .target()
            .try_id()
            .map(|id| id.to_owned())
            .hash(&mut hasher);
    }
    Ok(hasher.finish())
}

/// `message` with its body wrapped as `git log` and `but reword` expect.
pub fn wrapped_message(message: &str) -> String {
    but_core::commit::format_commit_message(message)
}

/// The branch of `segment`, with its pull request as the forge cache, `cached`, has it.
fn branch_from(
    ctx: &Context,
    cached: &HashMap<u64, but_forge::ForgeReview>,
    segment: &but_workspace::ref_info::Segment,
) -> Branch {
    let (name, ref_name) = match segment.ref_name() {
        Some(name) => (name.shorten().to_string(), Some(name.to_owned())),
        None => ("Unnamed branch".into(), None),
    };
    use but_core::ui::PushStatus as P;
    let push = match segment.push_status {
        P::NothingToPush => PushState::NothingToPush,
        P::UnpushedCommits => PushState::Unpushed,
        P::UnpushedCommitsRequiringForce => PushState::NeedsForce,
        P::CompletelyUnpushed => PushState::NeverPushed,
        P::Integrated => PushState::Integrated,
    };
    let review = (segment.metadata.as_ref())
        .and_then(|meta| meta.review.pull_request)
        .map(|number| reviews::review(ctx, cached, number as u64, &name, push));
    Branch {
        name,
        ref_name,
        commits: segment.commits.iter().map(commit_from).collect(),
        incoming: (segment.commits_on_remote.iter())
            .map(|commit| {
                let ((author, email), agent) = byline_of(&commit.author, &commit.committer);
                let (title, body) = subject_and_body(&commit.message.to_str_lossy());
                RemoteCommit {
                    id: CommitId(commit.id),
                    key: commit.change_id().to_string(),
                    authored: model::authored(&commit.author, commit.message.trim_end()),
                    title,
                    body,
                    author,
                    email,
                    agent,
                    time: commit.author.time.seconds,
                    merge: commit.parent_ids.len() > 1,
                    review: None,
                }
            })
            .collect(),
        remote: (segment.remote_tracking_ref_name.as_ref()).map(|name| name.shorten().to_string()),
        push,
        review,
    }
}

/// Where the target's new commits come from: the local target branch's upstream, as a pull
/// brings in and a pull request compares against, or with none configured, the branch itself.
pub(crate) fn target_source(
    repo: &gix::Repository,
    meta: &but_core::ref_metadata::ProjectMeta,
) -> Option<gix::refs::FullName> {
    match meta.remote_target_ref(repo).ok()? {
        Some(upstream) => Some(upstream),
        None => Some(
            meta.target_ref
                .as_ref()?
                .as_local_full_name_ref()
                .to_owned(),
        ),
    }
}

/// Whether the remote that remote-tracking branch `name` is of has any branches here.
fn remote_has_branches(repo: &gix::Repository, name: &gix::refs::FullNameRef) -> bool {
    let Some((remote, _)) =
        but_core::extract_remote_name_and_short_name(name, &repo.remote_names())
    else {
        return false;
    };
    let Ok(refs) = repo.references() else {
        return false;
    };
    let prefix = format!("refs/remotes/{remote}/");
    (refs
        .prefixed(prefix.as_str())
        .into_iter()
        .flatten()
        .flatten())
    .any(|branch| !branch.name().as_bstr().ends_with(b"/HEAD"))
}

pub(crate) fn ref_tip(
    repo: &gix::Repository,
    name: &gix::refs::FullNameRef,
) -> Option<gix::ObjectId> {
    Some(repo.find_reference(name).ok()?.peel_to_id().ok()?.detach())
}

/// What target `tip` has that what's checked out doesn't, as `but status` counts from where
/// they part: HEAD can be behind the stored target commit, as main added behind its upstream
/// is, or a branch applied from an older base leaves it, or have more, as a branch the target
/// was merged into does. Nothing when HEAD shares no history with the target, as an orphan
/// branch's, and with no HEAD yet, what's past the stored commit.
fn new_commits(
    repo: &gix::Repository,
    meta: &but_core::ref_metadata::ProjectMeta,
    tip: gix::ObjectId,
) -> HashSet<gix::ObjectId> {
    let hidden = match repo.head_id().ok().map(|id| id.detach()) {
        Some(head) if !matches!(repo.merge_base(head, tip), Ok(Some(_))) => return HashSet::new(),
        Some(head) => head,
        None => match meta.target_commit_id {
            Some(stored) => stored,
            None => return HashSet::new(),
        },
    };
    commits_past(repo, tip, hidden)
}

/// What `tip` has that `hidden` doesn't.
fn commits_past(
    repo: &gix::Repository,
    tip: gix::ObjectId,
    hidden: gix::ObjectId,
) -> HashSet<gix::ObjectId> {
    (repo.rev_walk([tip]).with_hidden([hidden]).all())
        .map(|walk| walk.filter_map(Result::ok).map(|info| info.id).collect())
        .unwrap_or_default()
}

/// Those of `new` on `tip`'s own line of history, each merge once, as `but status` counts
/// them.
fn first_parent_line(
    repo: &gix::Repository,
    tip: gix::ObjectId,
    new: &HashSet<gix::ObjectId>,
) -> HashSet<CommitId> {
    let mut run = HashSet::new();
    let mut at = Some(tip);
    while let Some(id) = at.filter(|id| new.contains(id)) {
        run.insert(CommitId(id));
        at = (repo.find_commit(id).ok())
            .and_then(|commit| commit.parent_ids().next())
            .map(|id| id.detach());
    }
    run
}

/// How many first parents lead back from `tip` to `base`, at most `max`; `None` when `base`
/// isn't among them.
fn first_parent_steps(
    repo: &gix::Repository,
    mut tip: gix::ObjectId,
    base: gix::ObjectId,
    max: usize,
) -> Option<usize> {
    let mut steps = 0;
    while tip != base {
        steps += 1;
        if steps > max {
            return None;
        }
        tip = repo.find_commit(tip).ok()?.parent_ids().next()?.detach();
    }
    Some(steps)
}

/// Who a commit is shown by, from its author and committer: see [`byline`].
fn byline_of(
    author: &gix::actor::Signature,
    committer: &gix::actor::Signature,
) -> ((String, String), Option<Agent>) {
    let owned = |who: &gix::actor::Signature| {
        let (name, email) = (who.name.to_str_lossy(), who.email.to_str_lossy());
        (name.into_owned(), email.into_owned())
    };
    byline(owned(author), owned(committer))
}

/// Who `commit` is shown by, as the repository's `mailmap` names them, as `git log` does: see
/// [`byline`].
fn commit_byline(
    mailmap: &gix::mailmap::Snapshot,
    commit: &gix::Commit<'_>,
) -> Result<((String, String), Option<Agent>)> {
    Ok(byline_of(
        &mailmap.resolve(commit.author()?),
        &mailmap.resolve(commit.committer()?),
    ))
}

/// `commit`'s first parent, if this clone has it: a shallow clone's oldest commits name
/// parents it doesn't have.
fn present_first_parent(commit: &gix::Commit<'_>) -> Option<gix::ObjectId> {
    let parent = commit.parent_ids().next()?.detach();
    commit.repo().has_object(parent).then_some(parent)
}

fn commit_from(local: &but_workspace::ref_info::LocalCommit) -> Commit {
    use but_workspace::ref_info::LocalCommitRelation as R;
    let inner = &local.inner;
    let ((author, email), agent) = byline_of(&inner.author, &inner.committer);
    Commit {
        id: CommitId(inner.id),
        key: inner.change_id().to_string(),
        authored: model::authored(&inner.author, inner.message.trim_end()),
        title: title(&inner.message),
        message: inner.message.to_str_lossy().trim_end().to_string(),
        author,
        email,
        agent,
        time: inner.author.time.seconds,
        state: match local.relation {
            R::LocalOnly => CommitState::Local,
            // The remote has an older version of it: amended or reworded since the push.
            R::LocalAndRemote(remote) if remote != inner.id => CommitState::Local,
            R::LocalAndRemote(_) => CommitState::Pushed,
            R::Integrated(_) => CommitState::Integrated,
        },
        conflicted: inner.has_conflicts,
        parent: inner.parent_ids.first().copied().map(CommitId),
        tree: inner.tree_id,
    }
}

/// What signed commit `id`, like "an SSH key", or `None` when it isn't signed. The signature
/// isn't checked: that takes the signer's public keys, which only the user's tools know.
pub fn commit_signer(path: &Path, id: CommitId) -> Result<Option<&'static str>> {
    use gix::objs::signature::Format;
    let ctx = open(path)?;
    let repo = ctx.repo.get()?;
    let commit = repo.find_commit(id.0)?;
    let signature = commit.signature()?;
    Ok(
        signature.map(|(signature, _)| match Format::from_signature(&signature) {
            Some(Format::OpenPgp) => "a GPG key",
            Some(Format::Ssh) => "an SSH key",
            Some(Format::X509) => "an X.509 certificate",
            None => "a key",
        }),
    )
}

/// A commit message's subject and body as Git and GitHub split them: the subject is its first
/// paragraph, its lines joined, so a title that runs on to a second line without a blank one
/// is all of it; the body is the rest, as written, as a pull request description takes it.
/// Without the codes a terminal colours text with, as test output pasted into one brings.
pub fn subject_and_body(message: &str) -> (String, String) {
    let message = printable(message);
    let blank = |line: &&str| line.trim().is_empty();
    let mut lines = message.lines().skip_while(blank);
    let subject: Vec<&str> = (lines.by_ref().take_while(|line| !blank(line)))
        .map(str::trim)
        .collect();
    let body: Vec<&str> = lines.skip_while(blank).collect();
    (subject.join(" "), body.join("\n").trim_end().to_owned())
}

/// `text` without a terminal's escape sequences, `ESC [`, its parameters and its final letter,
/// nor other control characters but line breaks and tabs.
fn printable(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match c {
            '\u{1b}' if chars.as_str().starts_with('[') => {
                chars.next();
                // Parameters sort below `@`, the final letter from it.
                chars.by_ref().find(|c| ('@'..='~').contains(c));
            }
            '\n' | '\t' => out.push(c),
            c if c.is_control() => {}
            c => out.push(c),
        }
    }
    out
}

/// What commit `id` is shown by, where no [`Commit`] is at hand for its
/// [`short_reference`](Commit::short_reference): the start of the change ID it carries, or its
/// short sha.
fn short_reference(repo: &gix::Repository, id: CommitId) -> String {
    use gix::prelude::ObjectIdExt as _;

    let carried = but_core::Commit::from_id(id.0.attach(repo))
        .ok()
        .and_then(|commit| commit.headers()?.change_id);
    carried.map_or_else(
        || id.short(),
        |change_id| model::short_change_id(&change_id.to_string()),
    )
}

/// A commit message or comment's subject, as [`subject_and_body`] has it.
fn title(message: &[u8]) -> String {
    subject_and_body(&message.to_str_lossy()).0
}

fn file_change(change: but_core::TreeChange) -> FileChange {
    use but_core::TreeStatus as S;
    let (kind, previous_path) = match &change.status {
        S::Addition { .. } => (ChangeKind::Added, None),
        S::Deletion { .. } => (ChangeKind::Deleted, None),
        S::Modification { .. } => (ChangeKind::Modified, None),
        S::Rename { previous_path, .. } => (
            ChangeKind::Renamed,
            Some(previous_path.to_str_lossy().into_owned()),
        ),
    };
    FileChange {
        path: change.path.to_str_lossy().into_owned(),
        previous_path,
        kind,
        modified: None,
        size: None,
        conflicted: false,
        lines: None,
        converted: false,
        change,
    }
}

#[cfg(test)]
impl FileChange {
    /// A modified file at `path`, with null blobs either side.
    pub fn bare(path: &str) -> Self {
        let state = ChangeState {
            id: gix::ObjectId::null(gix::hash::Kind::Sha1),
            kind: gix::object::tree::EntryKind::Blob,
        };
        file_change(TreeChange {
            path: path.into(),
            status: TreeStatus::Modification {
                previous_state: state,
                state,
                flags: None,
            },
        })
    }
}

/// Past this many uncommitted files, as an agent's generated output can make, their lines
/// aren't counted: reading them all would hold up every reload.
const COUNT_LINES_UP_TO: usize = 300;

/// What status says changed in `repo`'s checkout, but for the repository's linked worktrees
/// inside it, as agents' under `.claude/worktrees`, which look to status like repositories
/// added: they're checkouts of their own, which committing would record and discarding would
/// reset.
fn own_changes(repo: &gix::Repository) -> Result<but_core::WorktreeChanges> {
    let mut changes = but_core::diff::worktree_changes(repo)?;
    let workdir = repo
        .workdir()
        .and_then(|dir| std::fs::canonicalize(dir).ok());
    let inside = |base: std::path::PathBuf| -> Option<bstr::BString> {
        let base = std::fs::canonicalize(base).ok()?;
        let path = base.strip_prefix(workdir.as_ref()?).ok()?.to_owned();
        Some(
            gix::path::to_unix_separators_on_windows(gix::path::into_bstr(path).ok()?).into_owned(),
        )
    };
    let linked: Vec<bstr::BString> = (repo.worktrees().into_iter().flatten())
        .filter_map(|wt| inside(wt.base().ok()?))
        .collect();
    changes
        .changes
        .retain(|change| !linked.contains(&change.path));
    Ok(changes)
}

/// Uncommitted files, each with when it was last written and, while there are few enough,
/// the lines it adds and removes, and the files the index has conflicted, as a merge leaves
/// them. A file `previous` has with the same change, written at the same time, keeps the lines
/// counted then: while an agent writes, most files stay as they were between reads.
fn worktree_files(repo: &gix::Repository, previous: &[FileChange]) -> Result<Vec<FileChange>> {
    let changes = own_changes(repo)?;
    // Status leaves out files with unresolved index conflicts; they're changes too.
    let conflicted = conflicted_changes(repo, &changes.ignored_changes)?;
    let count = conflicted.len() + changes.changes.len() <= COUNT_LINES_UP_TO;
    let counted: HashMap<&bstr::BStr, &FileChange> = (previous.iter())
        .filter(|file| file.lines.is_some())
        .map(|file| (file.change.path.as_bstr(), file))
        .collect();
    let lines = |change: &but_core::TreeChange, modified: Option<i64>, size: Option<u64>| {
        let kept = counted.get(change.path.as_bstr()).filter(|old| {
            (old.modified, old.size) == (modified, size)
                && same_change(&old.change.status, &change.status)
        });
        if let Some(old) = kept {
            return old.lines;
        }
        match change.unified_patch(repo, 0) {
            Ok(Some(but_core::UnifiedPatch::Patch {
                lines_added,
                lines_removed,
                ..
            })) => Some((lines_added, lines_removed)),
            _ => None,
        }
    };
    let changes = changes.changes.into_iter().map(|change| (change, false));
    // Conflicted first, as a conflicted commit lists them: they're what needs doing.
    Ok((conflicted.into_iter().map(|change| (change, true)))
        .chain(changes)
        .map(|(change, conflicted)| {
            let (modified, size) = stamp(repo, change.path.as_bstr());
            FileChange {
                modified,
                size,
                conflicted,
                lines: count.then(|| lines(&change, modified, size)).flatten(),
                ..file_change(change)
            }
        })
        .collect())
}

/// Whether `a` and `b` are the same kind of change from the same base to the same state, as
/// far as status knows it: a worktree file's state isn't hashed, so its write time tells.
fn same_change(a: &but_core::TreeStatus, b: &but_core::TreeStatus) -> bool {
    let state = |s: but_core::ChangeState| (s.id, s.kind);
    let before = |status: &but_core::TreeStatus| {
        (status.previous_state_and_path()).map(|(s, path)| (state(s), path.map(ToOwned::to_owned)))
    };
    a.kind() == b.kind() && before(a) == before(b) && a.state().map(state) == b.state().map(state)
}

/// When the file at `path` in `repo`'s checkout was last written and its size, as
/// [`FileChange`] keeps them to tell whether it changed since; a deleted file has neither.
fn stamp(repo: &gix::Repository, path: &bstr::BStr) -> (Option<i64>, Option<u64>) {
    let metadata = metadata(repo, path);
    let size = metadata.as_ref().map(|metadata| metadata.len());
    (metadata.as_ref().and_then(millis), size)
}

/// The file at `path` in `repo`'s checkout, as `lstat` sees it; a deleted file has none.
fn metadata(repo: &gix::Repository, path: &bstr::BStr) -> Option<std::fs::Metadata> {
    let path = repo.workdir()?.join(gix::path::from_bstr(path).ok()?);
    path.symlink_metadata().ok()
}

/// When `metadata`'s file was last written, in milliseconds since the Unix epoch.
fn millis(metadata: &std::fs::Metadata) -> Option<i64> {
    let since_epoch = metadata
        .modified()
        .ok()?
        .duration_since(std::time::UNIX_EPOCH)
        .ok()?;
    i64::try_from(since_epoch.as_millis()).ok()
}

/// The files Git's index still has conflicted, as changes from `HEAD` to what's on disk:
/// a merge leaves its conflicts there, and status passes over them.
fn conflicted_changes(
    repo: &gix::Repository,
    ignored: &[IgnoredWorktreeChange],
) -> Result<Vec<TreeChange>> {
    let conflicted = |change: &&IgnoredWorktreeChange| {
        change.status == IgnoredWorktreeTreeChangeStatus::Conflict
    };
    // Status runs on every change to the worktree; most of the time nothing's conflicted.
    if !ignored.iter().any(|change| conflicted(&change)) {
        return Ok(Vec::new());
    }
    let head = repo.head_tree()?;
    let on_disk = |kind| ChangeState {
        id: gix::ObjectId::null(repo.object_hash()),
        kind,
    };
    let mut changes = Vec::new();
    for change in ignored.iter().filter(conflicted) {
        let path = gix::path::from_bstr(change.path.as_bstr())?;
        let status = match head.lookup_entry_by_path(path)? {
            Some(entry) => {
                let kind = entry.mode().kind();
                TreeStatus::Modification {
                    previous_state: ChangeState {
                        id: entry.object_id(),
                        kind,
                    },
                    state: on_disk(kind),
                    flags: None,
                }
            }
            None => TreeStatus::Addition {
                state: on_disk(gix::object::tree::EntryKind::Blob),
                is_untracked: false,
            },
        };
        changes.push(TreeChange {
            path: change.path.clone(),
            status,
        });
    }
    Ok(changes)
}

/// Whether the project folder at `path` is gone, as after it was moved or deleted. Off the UI
/// thread, as a disk that's asleep or a network mount that hangs would freeze it.
pub async fn folder_gone(path: std::path::PathBuf) -> bool {
    run(move || Ok(!path.exists())).await.unwrap_or(false)
}

pub use but_workspace::ref_info::CommitsAboveWorkspaceCommit;

/// What a project that failed to load needs said beyond its error.
#[derive(Default)]
pub struct LoadFailure {
    /// Its folder is gone, which is said instead of the error.
    pub folder_gone: bool,
    /// Its folder is there but holds no repository any more, as while it's being deleted, which
    /// is said instead too.
    pub repo_gone: bool,
    /// Its index is sparse, which the engine can't read yet, and which is said instead.
    pub sparse_index: bool,
    /// What to pick a target from, when the one an older GitButler stored names no single branch.
    pub target_choice: Option<TargetChoice>,
    /// Commits made on top of the workspace commit outside GitButler, as by `git commit`, which
    /// keep it from being read, and which is said instead.
    pub commits_above: Option<CommitsAboveWorkspaceCommit>,
}

/// What's behind `err`, if loading the project at `path` failed. Off the UI thread, as finding
/// out reads the disk.
pub async fn load_failure(path: std::path::PathBuf, err: Option<&anyhow::Error>) -> LoadFailure {
    let Some(err) = err else {
        return LoadFailure::default();
    };
    let unresolved = unresolved_target(err).cloned();
    let commits_above = err.downcast_ref().copied();
    run(move || {
        let folder_gone = !path.exists();
        let repo = gix::open(&path);
        Ok(LoadFailure {
            folder_gone,
            repo_gone: !folder_gone && repo.as_ref().is_err_and(|err| err.is_not_found()),
            sparse_index: (repo.ok())
                .and_then(|repo| repo.index_or_empty().ok())
                .is_some_and(|index| index.is_sparse()),
            target_choice: unresolved.and_then(|target| target_choice(&path, &target)),
            commits_above,
        })
    })
    .await
    .unwrap_or_default()
}

/// Why a project or its target couldn't be read: the engine's own words, except for a target
/// an older GitButler stored that names no single local branch, which the project's page asks
/// to pick, as [`TargetChoice`].
pub fn read_failure(err: &anyhow::Error) -> String {
    match unresolved_target(err) {
        Some(_) => "Choose which branch is its target".to_owned(),
        None => format!("{err:#}"),
    }
}

/// The target `err` failed on, if it's a remote branch an older GitButler stored that no
/// local branch tracks, or several do.
fn unresolved_target(err: &anyhow::Error) -> Option<&gix::refs::FullName> {
    use but_core::ref_metadata::UnresolvedLegacyTargetRefError;
    (err.downcast_ref::<UnresolvedLegacyTargetRefError>()).map(|err| &err.target_ref)
}

/// A target an older GitButler stored as a remote branch, like origin/main, that names no
/// single local branch: the local branches tracking it, when several do, or with none tracking
/// it, the one named as it, like main, that picking `remote` makes track it.
#[derive(Debug, Clone, PartialEq)]
pub struct TargetChoice {
    pub remote: FullName,
    pub branches: Vec<FullName>,
    /// The branch named as `remote` when none tracks it, and whether picking it creates it.
    /// None when the remote branch is gone too.
    pub to_track: Option<(FullName, bool)>,
}

/// What to choose when the project at `path` has `target`, a remote branch no single local
/// branch tracks: one of those tracking it, or with none, the one named as it.
fn target_choice(path: &Path, target: &gix::refs::FullName) -> Option<TargetChoice> {
    let repo = gix::open(path).ok()?;
    let references = repo.references().ok()?;
    let tracks = |name: &gix::refs::FullNameRef| {
        (repo.branch_remote_tracking_ref_name(name, gix::remote::Direction::Fetch))
            .and_then(Result::ok)
            .is_some_and(|upstream| upstream.as_ref() == target.as_ref())
    };
    let branches: Vec<FullName> = (references.local_branches().ok()?)
        .filter_map(Result::ok)
        .filter(|branch| tracks(branch.name()))
        .map(|branch| branch.name().to_owned())
        .collect();
    let to_track = (branches.is_empty())
        .then(|| {
            repo.try_find_reference(target.as_ref()).ok()??;
            let (local, _) =
                (repo.upstream_branch_and_remote_for_tracking_branch(target.as_ref())).ok()??;
            let new = repo.try_find_reference(local.as_ref()).ok()?.is_none();
            Some((local, new))
        })
        .flatten();
    Some(TargetChoice {
        remote: target.clone(),
        branches,
        to_track,
    })
}

pub fn is_author_missing(err: &anyhow::Error) -> bool {
    err.downcast_ref::<but_error::Code>() == Some(&but_error::Code::AuthorMissing)
}

/// What a failed operation's card says: the engine's own words, except where those name a
/// commit the user never saw, or leave out what the engine did about it.
pub fn failure_detail(err: &anyhow::Error) -> String {
    match err.downcast_ref::<but_error::Code>() {
        Some(but_error::Code::ConflictedCommitCheckout) => {
            "That would leave the checked-out commit conflicted, which Git can't check out."
                .to_owned()
        }
        // The engine turns signing off for the project then, and the next commit would
        // quietly go unsigned. Why first, as the card shows a few lines.
        Some(but_error::Code::CommitSigningFailed) => format!(
            "{}\nThat turns commit signing off for this project, unless gitbutler.signCommits \
             is set in your global Git config. Check Sign commits in Project settings.",
            signing_failure(err)
        ),
        // As on a new machine, where the engine's own words name its code.
        Some(but_error::Code::AuthorMissing) => "Git doesn't know your name and email yet. \
            Set user.name and user.email with git config --global, then try again."
            .to_owned(),
        // A precondition says what stopped it in the user's words; the context wrapped
        // around it names refs and hashes, which a short card fills up with.
        _ => match err.downcast_ref::<but_error::Context>() {
            Some(said) if said.code == but_error::Code::PreconditionFailed => said.to_string(),
            // Without the code's own name, as `DefaultTerminalNotFound`, which is for code.
            _ => {
                let code = err
                    .downcast_ref::<but_error::Code>()
                    .map(ToString::to_string);
                (err.chain().map(ToString::to_string))
                    .filter(|said| Some(said) != code.as_ref())
                    .collect::<Vec<_>>()
                    .join(": ")
            }
        },
    }
}

/// Why signing failed, in the signing program's own last words, as gpg's "signing failed: No
/// secret key", rather than how it was run, which a card cuts off before them; or which
/// program couldn't be run.
fn signing_failure(err: &anyhow::Error) -> String {
    let values = err
        .downcast_ref::<gix::Error>()
        .map(gix::Error::metadata_merged);
    let value = |key: &str| match values.as_ref()?.get(key)? {
        gix::error::MetadataValue::Bytes(bytes) => {
            Some(String::from_utf8_lossy(bytes).into_owned())
        }
        gix::error::MetadataValue::Path(path) => Some(path.display().to_string()),
        other => Some(other.to_string()),
    };
    // gpg reports its status on the same stream, in lines of its own.
    let said = value("stderr").and_then(|said| {
        (said.lines().map(str::trim))
            .rfind(|l| !l.is_empty() && !l.starts_with("[GNUPG:]"))
            .map(str::to_owned)
    });
    // With no exit code, it never ran.
    match (
        said,
        value("program").filter(|_| value("exit_code").is_none()),
    ) {
        (Some(said), _) => said,
        (None, Some(program)) => format!("Couldn't run {program}: {}", err.root_cause()),
        (None, None) => err.root_cause().to_string(),
    }
}

/// `name` as a branch's short name, as the engine normalizes it, or `None` when Git doesn't
/// allow it.
pub fn branch_name(name: &str) -> Option<String> {
    but_core::branch::normalize_short_name(name)
        .ok()
        .map(|short| short.to_string())
}

#[cfg(test)]
mod message_tests {
    use super::subject_and_body;

    #[test]
    fn the_subject_is_the_first_paragraph_as_git_has_it() {
        assert_eq!(
            subject_and_body("Fix scanner crash\non empty directories\n\nWhy.\n"),
            (
                "Fix scanner crash on empty directories".into(),
                "Why.".into()
            ),
            "with no blank line, the next line is the subject's too, as `git log --oneline` shows"
        );
        assert_eq!(
            subject_and_body("\n\nLeading blank\n"),
            ("Leading blank".into(), String::new()),
            "blank lines before it aren't the subject"
        );
        assert_eq!(
            subject_and_body("Add a flag\n\n    cargo run -- --flag\n- a\n  - nested\n\n").1,
            "    cargo run -- --flag\n- a\n  - nested",
            "the body keeps its indentation, as Markdown's code blocks and nested lists need it"
        );
        assert_eq!(
            subject_and_body("\u{1b}[31;1mFAIL\u{1b}[0m fix flaky test\r\n\r\nSee \u{7}run.\n").0,
            "FAIL fix flaky test",
            "a terminal's colour codes and control characters don't show"
        );
    }
}

#[cfg(test)]
mod behind_tests {
    use but_core::ref_metadata::{LocalRefName, ProjectMeta};

    use crate::backend::ops::tests::{git, head, repo_with};

    #[test]
    fn whats_new_is_what_the_checkout_lacks_past_the_stored_commit() {
        let dir = repo_with("one\n");
        let path = dir.path();
        let commit = |message: &str| {
            git(path, &["commit", "-q", "--allow-empty", "-m", message]);
            head(path).0
        };
        let stored = head(path).0;
        git(path, &["checkout", "-q", "-b", "feature"]);
        commit("feature work");
        git(path, &["checkout", "-q", "main"]);
        commit("two");
        commit("three");
        git(path, &["checkout", "-q", "feature"]);
        git(path, &["merge", "-q", "--no-edit", "main"]);
        git(path, &["checkout", "-q", "main"]);
        let tip = commit("four");
        let mut meta = ProjectMeta {
            target_ref: Some(LocalRefName::new("refs/heads/main".try_into().unwrap()).unwrap()),
            target_commit_id: Some(stored),
            ..ProjectMeta::default()
        };
        let new = |meta: &ProjectMeta| {
            let repo = gix::open(path).unwrap();
            let new = super::new_commits(&repo, meta, tip);
            (super::first_parent_line(&repo, tip, &new).len(), new.len())
        };

        git(path, &["checkout", "-q", "feature"]);
        assert_eq!(
            new(&meta),
            (1, 1),
            "a branch that merged main in has two and three already, as `but status` says"
        );
        git(path, &["checkout", "-q", "--orphan", "pages"]);
        commit("pages");
        assert_eq!(
            new(&meta),
            (0, 0),
            "nothing is new to a checkout that shares no history with the target"
        );
        git(path, &["checkout", "-q", "-b", "old", &stored.to_string()]);
        let past = ProjectMeta {
            target_commit_id: Some(tip),
            ..meta.clone()
        };
        assert_eq!(
            new(&past),
            (3, 3),
            "a checkout behind the stored commit, as a branch applied from an older base \
             leaves it, lacks what came after"
        );
        git(path, &["checkout", "-q", "-f", "main"]);
        git(path, &["reset", "-q", "--hard", "HEAD~2"]);
        meta.target_commit_id = Some(tip);
        assert_eq!(
            new(&meta),
            (2, 2),
            "main checked out behind the stored commit lacks what it hasn't pulled yet"
        );
    }
}

#[cfg(test)]
mod failure_tests {
    use super::{failure_detail, read_failure};

    #[test]
    fn a_legacy_target_naming_no_single_branch_asks_to_pick_one() {
        use but_core::ref_metadata::{
            UnresolvedLegacyTargetReason, UnresolvedLegacyTargetRefError,
        };
        for reason in [
            UnresolvedLegacyTargetReason::MultipleTrackingBranches,
            UnresolvedLegacyTargetReason::NoTrackingBranch,
        ] {
            let err = anyhow::anyhow!("origin/main is no local branch").context(
                UnresolvedLegacyTargetRefError {
                    target_ref: "refs/remotes/origin/main".try_into().unwrap(),
                    reason,
                    track_command: None,
                },
            );
            assert_eq!(
                read_failure(&err),
                "Choose which branch is its target",
                "the project's page asks for the branch, {reason:?}"
            );
        }
    }

    #[test]
    fn a_refused_conflicted_checkout_says_why_without_a_hash() {
        let err = anyhow::anyhow!(but_error::Code::ConflictedCommitCheckout)
            .context("Refusing to check out conflicted commit 7c20f085")
            .context("Moving the commit");
        assert!(
            failure_detail(&err).starts_with("That would leave the checked-out commit"),
            "the engine's code is found under the context it adds"
        );
        let err = anyhow::anyhow!(but_error::Code::CommitSigningFailed).context("Signing failed");
        assert!(
            failure_detail(&err).contains("turns commit signing off"),
            "the engine turned signing off, which the next commit would otherwise not show"
        );
        use gix::error::ErrorExt as _;
        let refused = gix::error::message("Signing program failed")
            .with_program("/usr/local/bin/gpg")
            .with(
                "stderr",
                b"gpg: skipped \"ABC\": No secret key\n[GNUPG:] INV_SGNR 9 ABC\n\
                  gpg: signing failed: No secret key\n[GNUPG:] FAILURE sign 17\n"
                    .to_vec(),
            )
            .raise();
        let err = anyhow::Error::from(refused)
            .context("Failed to sign commit")
            .context(but_error::Code::CommitSigningFailed);
        assert!(
            failure_detail(&err).starts_with("gpg: signing failed: No secret key\n"),
            "gpg's own last line says why, first, not how it was run, nor its status lines"
        );
        let err = anyhow::anyhow!(
            but_error::Context::new("Uncommitted files would be overwritten by checkout: \"a.rs\"")
                .with_code(but_error::Code::PreconditionFailed)
        )
        .context("Could not safely check out 'refs/heads/b' from 1234 to 5678");
        assert_eq!(
            failure_detail(&err),
            "Uncommitted files would be overwritten by checkout: \"a.rs\"",
            "what the engine says stopped it, not the hashes of what it was doing"
        );
        let err = anyhow::anyhow!("No author is configured in Git")
            .context(but_error::Code::AuthorMissing);
        assert!(
            failure_detail(&err).starts_with("Git doesn't know your name and email yet."),
            "what to set, without the engine's code name"
        );
    }
}

#[cfg(test)]
mod lane_tests {
    use std::path::Path;

    use crate::backend::model::build::{describe, describe_chain};
    use crate::backend::ops::tests::{branch_named, git, repo_with, target_origin_main};
    use crate::backend::ops::{
        CreateBranchAtCommit, CreateDependentBranch, Destination, InsertEmptyCommit, RenameBranch,
    };
    use crate::backend::{Checkout, CommitId};

    /// A stack `bottom < middle < top` with a commit each beside an empty `beside`, which keeps
    /// `top` out of the main checkout, and linked worktrees `wt` on `middle` with a commit of
    /// its own, `wt-top` with `top` checked out, and `wt-stacked` on `wt`.
    pub(super) fn linked_workspace(test: impl FnOnce(&Path)) {
        but_testsupport::isolated_app_data_dir(|| {
            let dir = repo_with("one\n");
            let path = dir.path();
            target_origin_main(path);
            let mut below = crate::backend::apply(path, branch_named("bottom"))
                .unwrap()
                .0;
            let at = Destination::Branch(below.clone());
            crate::backend::apply(path, InsertEmptyCommit { at }).unwrap();
            for name in ["middle", "top"] {
                let new = crate::backend::apply(path, CreateDependentBranch { below })
                    .unwrap()
                    .0;
                let rename = RenameBranch {
                    branch: new,
                    name: name.into(),
                };
                below = crate::backend::apply(path, rename).unwrap().0;
                let at = Destination::Branch(below.clone());
                crate::backend::apply(path, InsertEmptyCommit { at }).unwrap();
            }
            crate::backend::apply(path, branch_named("beside")).unwrap();

            let ctx = super::open(path).unwrap();
            (ctx.db.get_cache_mut().unwrap())
                .worktree_meta_mut()
                .mark_adopted()
                .unwrap();
            drop(ctx);
            let outside = tempfile::tempdir().unwrap();
            let at = |name: &str| outside.path().join(name).to_str().unwrap().to_owned();
            git(
                path,
                &["worktree", "add", "-q", "-b", "wt", &at("wt"), "middle"],
            );
            git(
                Path::new(&at("wt")),
                &["commit", "-q", "--allow-empty", "-m", "wt work"],
            );
            git(path, &["worktree", "add", "-q", &at("wt-top"), "top"]);
            git(
                path,
                &[
                    "worktree",
                    "add",
                    "-q",
                    "-b",
                    "wt-stacked",
                    &at("wt-stacked"),
                    "wt",
                ],
            );
            test(path);
        })
    }

    #[test]
    fn a_worktree_lane_loads_its_own_branches() {
        linked_workspace(|path| {
            let loaded = crate::backend::load_workspace(path, Default::default()).unwrap();
            let worktree = |name: &str| (loaded.worktrees.iter()).find(|wt| wt.name == name);
            git(
                &worktree("wt").unwrap().path,
                &["commit", "-q", "--allow-empty", "-m", "more"],
            );
            let wt_work = git(path, &["rev-parse", "wt~"]);
            let wt_work = CommitId(gix::ObjectId::from_hex(wt_work.trim().as_bytes()).unwrap());
            let at_work = CreateBranchAtCommit {
                commit: wt_work,
                below: false,
            };
            crate::backend::apply(path, at_work).unwrap();
            let wt_top = worktree("wt-top");
            let out = std::process::Command::new("git")
                .current_dir(&wt_top.unwrap().path)
                .args(["reset", "-q", "--soft", "HEAD"])
                .env("GIT_COMMITTER_DATE", "2090-01-01 00:00:00 +0000")
                .output()
                .unwrap();
            assert!(out.status.success(), "{out:?}");
            let tree = git(path, &["rev-parse", "HEAD^{tree}"]);
            let mut upstream = git(path, &["rev-parse", "origin/main"]);
            for n in 0..2 {
                let message = format!("upstream {n}");
                let parent = upstream.trim().to_owned();
                upstream = git(
                    path,
                    &["commit-tree", tree.trim(), "-p", &parent, "-m", &message],
                );
            }
            git(
                path,
                &["update-ref", "refs/remotes/origin/main", upstream.trim()],
            );
            let outside = tempfile::tempdir().unwrap();
            for (name, from) in [("agent1", "origin/main"), ("agent2", "origin/main~1")] {
                let at = outside.path().join(name);
                let at = at.to_str().unwrap();
                git(path, &["worktree", "add", "-q", "-b", name, at, from]);
                git(
                    Path::new(at),
                    &["commit", "-q", "--allow-empty", "-m", name],
                );
            }
            let workspace = crate::backend::load_workspace(path, Default::default()).unwrap();
            let linked: Vec<_> = (workspace.lanes.iter())
                .filter_map(|lane| match &lane.checkout {
                    Checkout::Main => None,
                    Checkout::Linked(name) => Some(name.to_string()),
                })
                .collect();
            let listed: Vec<_> = (workspace.worktrees.iter())
                .map(|wt| wt.name.to_string())
                .collect();
            assert_eq!(listed[0], "wt-top", "its reflog moved last");
            assert_eq!(
                linked, listed,
                "the lanes are in the order the worktrees list"
            );
            // `top`, checked out in wt-top, names an empty segment in that lane, which leaves
            // its commit in the stack unnamed, and wt-top resting on it.
            // agent2, started from the target's commit agent1 runs down through, rests on agent1.
            snapbox::assert_data_eq!(
                describe(&workspace)
                    + &describe_chain(
                        &workspace,
                        &crate::backend::model::build::full("refs/heads/agent2")
                    ),
                snapbox::str![[r#"
Main: [Unnamed branch, middle, bottom]
Main: [beside]
agent1: [agent1 (checked out)]
agent2: [agent2 (checked out)] rests on agent1~2
wt: [wt (checked out), t-branch-1] rests on middle
wt-stacked: [wt-stacked (checked out)] rests on t-branch-1
wt-top: [top (checked out)] rests on Unnamed branch
agent2: [agent2 (checked out)]
agent1: [agent1 (checked out)] from agent1~2
history: [agent2, agent1~2]

"#]]
            );
        })
    }

    #[test]
    fn a_worktrees_commits_stay_once_the_target_has_them() {
        but_testsupport::isolated_app_data_dir(|| {
            let dir = repo_with("one\n");
            let path = dir.path();
            target_origin_main(path);
            crate::backend::apply(path, branch_named("beside")).unwrap();
            let ctx = super::open(path).unwrap();
            (ctx.db.get_cache_mut().unwrap())
                .worktree_meta_mut()
                .mark_adopted()
                .unwrap();
            drop(ctx);
            let outside = tempfile::tempdir().unwrap();
            let at = outside.path().join("agent");
            git(
                path,
                &["worktree", "add", "-q", "-b", "agent", at.to_str().unwrap()],
            );
            for message in ["one", "two"] {
                git(&at, &["commit", "-q", "--allow-empty", "-m", message]);
            }
            let titles = || {
                let workspace = crate::backend::load_workspace(path, Default::default()).unwrap();
                let lane = workspace.worktree_lane("agent".into()).unwrap();
                (lane.branches.iter())
                    .flat_map(|branch| &branch.commits)
                    .map(|commit| commit.title.clone())
                    .collect::<Vec<_>>()
            };
            let tree = git(path, &["rev-parse", "agent^{tree}"]);
            let merge = git(
                path,
                &[
                    "commit-tree",
                    tree.trim(),
                    "-p",
                    "main",
                    "-p",
                    "agent",
                    "-m",
                    "Merge",
                ],
            );
            git(
                path,
                &["update-ref", "refs/remotes/origin/main", merge.trim()],
            );
            assert_eq!(titles(), ["two", "one"], "merged in, as a pull request is");
            git(path, &["update-ref", "refs/remotes/origin/main", "agent"]);
            assert_eq!(titles(), ["two", "one"], "fast-forwarded onto");
        })
    }
}
