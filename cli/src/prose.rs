//! Terminal Markdown for authored prose only. Proofs and signatures are literal Lean.
use crate::clean;
use pulldown_cmark::{Event, Options, Parser, Tag, TagEnd};
use ratatui::prelude::*;
use std::{borrow::Cow, sync::LazyLock};
use techxt::{Converter, convert::FontStyle};

// Reuse the definition tables. Upright variables match the surrounding Lean
// text, while explicit alphabets such as \mathbb still carry their meaning.
static MATH: LazyLock<Converter> = LazyLock::new(|| {
    Converter::builder()
        .math_font(FontStyle::Default)
        .build()
        .expect("valid built-in math definitions")
});

fn math(source: &str) -> String {
    // Do not silently drop an unknown operator or show a partially parsed proof.
    if let Ok(output) = MATH.latex_to_text(&format!("${source}$"))
        && output.diagnostics.is_empty()
        && !output.text.trim().is_empty()
    {
        clean(output.text.trim())
    } else {
        clean(source)
    }
}

// Game authors sometimes put whitespace just inside single dollars. CommonMark
// treats those as literal text. Normalize only paired, literal dollar events,
// leaving code, escaped dollars, and already recognized math to the parser.
fn normalize_math(source: &str) -> Cow<'_, str> {
    if !source.contains("$ ") && !source.contains(" $") {
        return Cow::Borrowed(source);
    }
    let mut open = None;
    let mut output = String::new();
    let mut copied = 0;
    for (event, range) in Parser::new_ext(source, Options::ENABLE_MATH).into_offset_iter() {
        match event {
            Event::Text(ref text)
                if text.as_ref() == "$"
                    && &source[range.clone()] == "$"
                    && !source[..range.start].ends_with('\\') =>
            {
                let Some(start) = open.take() else {
                    open = Some(range.end);
                    continue;
                };
                let body = &source[start..range.start];
                let trimmed = body.trim();
                if trimmed.len() == body.len()
                    || trimmed.is_empty()
                    || source[range.end..].starts_with(|c: char| c.is_ascii_digit())
                {
                    continue;
                }
                output.push_str(&source[copied..start]);
                output.push_str(trimmed);
                copied = range.start;
            }
            Event::Text(_) | Event::SoftBreak => {}
            _ => open = None,
        }
    }
    if copied == 0 {
        return Cow::Borrowed(source);
    }
    output.push_str(&source[copied..]);
    Cow::Owned(output)
}

pub fn title(source: &str) -> String {
    render(source)
        .iter()
        .map(Line::to_string)
        .collect::<Vec<_>>()
        .join(" ")
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
}

pub fn render(source: &str) -> Vec<Line<'static>> {
    let source = source
        .strip_prefix("*(lean docstring)*")
        .unwrap_or(source)
        .trim_start_matches("\\\r\n")
        .trim_start_matches("\\\n")
        .trim();
    let mut rows = Vec::new();
    let mut row = Line::default();
    let mut styles = Vec::new();
    let mut style = Style::new();
    let mut lists = Vec::new();
    let mut code = false;
    let finish = |rows: &mut Vec<_>, line: &mut Line<'static>| {
        if !line.spans.is_empty() {
            rows.push(std::mem::take(line));
        }
    };
    let source = normalize_math(source);
    for event in Parser::new_ext(&source, Options::ENABLE_MATH) {
        match event {
            Event::Start(tag) => {
                styles.push(style);
                match tag {
                    Tag::Heading { .. } => style = style.bold().cyan(),
                    Tag::Emphasis => style = style.italic(),
                    Tag::Strong => style = style.bold(),
                    Tag::Link { .. } => style = style.underlined().light_blue(),
                    Tag::BlockQuote(_) => row.push_span(Span::styled("│ ", Color::DarkGray)),
                    Tag::List(n) => lists.push(n),
                    Tag::Item => {
                        finish(&mut rows, &mut row);
                        let marker = if let Some(Some(n)) = lists.last_mut() {
                            let number = *n;
                            *n += 1;
                            format!("{number}. ")
                        } else {
                            "• ".into()
                        };
                        row.push_span(Span::styled(marker, Color::Cyan));
                    }
                    Tag::CodeBlock(_) => code = true,
                    _ => {}
                }
            }
            Event::End(tag) => {
                style = styles.pop().unwrap_or_default();
                match tag {
                    TagEnd::Paragraph
                    | TagEnd::Heading(_)
                    | TagEnd::Item
                    | TagEnd::List(_)
                    | TagEnd::CodeBlock => {
                        finish(&mut rows, &mut row);
                        if matches!(tag, TagEnd::List(_)) {
                            lists.pop();
                        }
                        if lists.is_empty() {
                            rows.push(Line::default());
                        }
                        code = false;
                    }
                    _ => {}
                }
            }
            Event::Text(text) if code => {
                for s in clean(&text).lines() {
                    rows.push(Line::styled(format!("  {s}"), Color::LightMagenta));
                }
            }
            Event::Text(text) => row.push_span(Span::styled(clean(&text), style)),
            Event::Code(s) => row.push_span(Span::styled(clean(&s), style.light_magenta())),
            Event::InlineMath(s) | Event::DisplayMath(s) => {
                let text = math(&s);
                for (i, line) in text.lines().enumerate() {
                    if i > 0 {
                        finish(&mut rows, &mut row);
                    }
                    row.push_span(Span::styled(line.to_owned(), style.yellow()));
                }
            }
            Event::SoftBreak => row.push_span(" "),
            Event::HardBreak => finish(&mut rows, &mut row),
            Event::InlineHtml(t) | Event::Html(t)
                if matches!(t.trim(), "<br>" | "<br/>" | "<br />") =>
            {
                finish(&mut rows, &mut row)
            }
            Event::Rule => rows.push(Line::styled("┄┄┄", Color::DarkGray)),
            _ => {}
        }
    }
    finish(&mut rows, &mut row);
    while rows.last().is_some_and(|l| l.spans.is_empty()) {
        rows.pop();
    }
    rows
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn markup_and_controls_do_not_leak_into_the_dock() {
        let rows = render(
            "*(lean docstring)*\\\n**Try** `rw` on $x = y$ with `$x$` &#27;[2J\n\n## Properties\n* `have h` adds\na hypothesis\n\n```lean\n  exact h\n```",
        );
        let text = rows
            .iter()
            .map(Line::to_string)
            .collect::<Vec<_>>()
            .join("\n");
        assert!(
            text.contains("Try rw on x = y with $x$")
                && text.contains("• have h adds a hypothesis")
                && text.contains("  exact h"),
            "{text}"
        );
        assert!(!text.contains(['`', '\x1b', '#']) && !text.contains("docstring"));
        assert_eq!(title("**Show** `x * y * z`"), "Show x * y * z");
    }

    #[test]
    fn nng_succ_inj_uses_readable_operators_with_or_without_padding() {
        let text = title(
            r"`succ_inj a b` proves $ (\operatorname{succ}(a) = \operatorname{succ}(b)) \implies a=b$. In other words, $\forall a, b \in  \mathbb{N}, ( \operatorname{succ}(a) = \operatorname{succ}(b)) \implies a=b$.",
        );
        assert_eq!(
            text,
            "succ_inj a b proves (succ(a) = succ(b)) ⟹ a = b. In other words, ∀a, b ∈ ℕ, (succ(a) = succ(b)) ⟹ a = b."
        );
    }

    #[test]
    fn game_math_includes_inline_and_display_notation() {
        assert_eq!(
            title(r"$$\frac{a+b}{2}$$ and $ x_i^2 $"),
            "(a + b)/2 and xᵢ²"
        );
        assert_eq!(title(r"$x \equiv y \pmod{n}$"), "x ≡ y (mod n)");
        assert_eq!(title(r"$\sqrt{x^2+y^2}$"), "√(x² + y²)");
    }

    #[test]
    fn unknown_commands_code_and_prices_are_not_reinterpreted() {
        assert_eq!(
            title(r"$\unknown{a}$ and $\frac{a}{$"),
            r"\unknown{a} and $\frac{a}{$"
        );
        assert_eq!(title(r"`$ \alpha $` and $\alpha$"), r"$ \alpha $ and α");
        assert_eq!(title(r"\$5 and \$10"), "$5 and $10");
        assert_eq!(title("$5 and $10"), "$5 and $10");
        assert_eq!(
            title("```lean\n-- $ \\forall x $\n```"),
            r"-- $ \forall x $"
        );
        assert_eq!(title("unclosed $ math"), "unclosed $ math");
    }
}
