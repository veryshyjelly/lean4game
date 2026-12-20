//! Terminal Markdown for authored prose only. Proofs and signatures are literal Lean.
use crate::clean;
use pulldown_cmark::{Event, Options, Parser, Tag, TagEnd};
use ratatui::prelude::*;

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
    for event in Parser::new_ext(source, Options::ENABLE_MATH) {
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
                row.push_span(Span::styled(clean(&s), style.yellow()))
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
}
