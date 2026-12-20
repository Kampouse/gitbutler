//! The review loop's wiring, at the foot of the AI page: where "Start agent review" pings
//! the agent, and the secret that signs the ping. Files under `~/.config/but-review`,
//! which the backend reads and this page writes, so both speak of one wiring.

use gpui::{Context, Entity, SharedString, Task, Window, prelude::*};

use super::{Card, Row, SettingsView, field_with_save};
use crate::backend;
use crate::backend::run;
use crate::theme::Theme;
use crate::ui::text_input::{InputEvent, TextInput};
use crate::ui::{ButtonStyle, button, dp, h_flex, muted};

pub(super) struct Review {
    url: Entity<TextInput>,
    secret: Entity<TextInput>,
    /// What's stored, which the fields reset to: the URL's `None` is the default gateway.
    url_stored: Option<String>,
    secret_stored: Option<String>,
    /// The test ping running, and what it came back with.
    testing: Task<()>,
    test_result: Option<Result<(), SharedString>>,
}

impl Review {
    pub(super) fn new(window: &mut Window, cx: &mut Context<SettingsView>) -> Self {
        let url_stored = backend::review_webhook_url_stored();
        let secret_stored = backend::review_webhook_secret_stored();
        let url = cx.new(|cx| TextInput::new(backend::HERMES_REVIEW_WEBHOOK, false, cx));
        let secret = cx.new(|cx| TextInput::new("Shared secret", false, cx).masked());
        url.update(cx, |input, cx| {
            input.set_text(url_stored.clone().unwrap_or_default(), cx)
        });
        secret.update(cx, |input, cx| {
            input.set_text(secret_stored.clone().unwrap_or_default(), cx)
        });
        for input in [&url, &secret] {
            cx.subscribe_in(
                input,
                window,
                |this, input, event, window, cx| match event {
                    InputEvent::Submit => SettingsView::save_review_field(this, input, cx),
                    InputEvent::Changed => cx.notify(),
                    InputEvent::Cancel => {
                        this.reset_review_field(input, cx);
                        this.back_to_search(window, cx);
                    }
                },
            )
            .detach();
        }
        Self {
            url,
            secret,
            url_stored,
            secret_stored,
            testing: Task::ready(()),
            test_result: None,
        }
    }

    /// The card, at the foot of the AI page: the loop's two fields and its test.
    pub(super) fn review_card(&self, window: &Window, cx: &Context<SettingsView>) -> Card {
        let field = |input: &Entity<TextInput>, stored: &str| {
            let changed = input.read(cx).text().trim() != stored;
            field_with_save(input, changed, SettingsView::save_review_field, window, cx)
        };
        let url_field = field(&self.url, self.url_stored.as_deref().unwrap_or(""));
        let secret_field = field(&self.secret, self.secret_stored.as_deref().unwrap_or(""));
        let url = Row::new(
            "Webhook URL",
            format!(
                "Where Start agent review pings the agent. Empty is this machine's gateway, \
                 {}.",
                backend::HERMES_REVIEW_WEBHOOK
            ),
            url_field,
        )
        .with_keywords("review loop hermes webhook url agent");
        let secret = Row::new(
            "Shared secret",
            "Signs every ping. Must match the gateway's subscription for the same event.",
            secret_field,
        )
        .with_keywords("review loop secret hmac webhook");
        let theme = Theme::get(cx);
        let test = h_flex()
            .gap(dp(8.))
            .items_center()
            .child(
                button("review-test", "Send test ping")
                    .style(ButtonStyle::Pop)
                    .on_click(cx.listener(|this, _, _, cx| this.send_review_test(cx))),
            )
            .children(self.test_result.as_ref().map(|result| match result {
                Ok(()) => muted("Reached the gateway: the wiring is live.", theme),
                Err(err) => muted(err.clone(), theme).text_color(theme.danger_text),
            }));
        Card::new(Some("Agent review loop"), vec![url, secret]).with_footer(test)
    }
}

impl SettingsView {
    /// Put what's stored back into the field, losing what was typed.
    fn reset_review_field(&self, input: &Entity<TextInput>, cx: &mut Context<Self>) {
        let text = if *input == self.review.url {
            self.review.url_stored.clone().unwrap_or_default()
        } else {
            self.review.secret_stored.clone().unwrap_or_default()
        };
        input.update(cx, |input, cx| input.set_text(text, cx));
    }

    /// Write the field's text to its file, and show that as stored. An empty URL is the
    /// default gateway again; an empty secret is no secret, which nothing then sends.
    fn save_review_field(&mut self, input: &Entity<TextInput>, cx: &mut Context<Self>) {
        let text = input.read(cx).text().trim().to_owned();
        let is_url = *input == self.review.url;
        let saved = if is_url {
            backend::set_review_webhook_url((!text.is_empty()).then_some(text.as_str()))
                .map(|()| self.review.url_stored = (!text.is_empty()).then_some(text))
        } else {
            if text.is_empty() {
                return;
            }
            backend::set_review_webhook_secret(&text)
                .map(|()| self.review.secret_stored = Some(text))
        };
        self.review.test_result = saved.err().map(|err| Err(err.to_string().into()));
        cx.notify();
    }

    /// Fire a signed ping the gateway has no route for: it answers, and nothing starts.
    fn send_review_test(&mut self, cx: &mut Context<Self>) {
        self.review.test_result = None;
        self.review.testing = cx.spawn(async move |this, cx| {
            let result = run(backend::review_test_ping).await;
            this.update(cx, |this, cx| {
                this.review.test_result = Some(result.map_err(|err| err.to_string().into()));
                cx.notify();
            })
            .ok();
        });
    }
}
