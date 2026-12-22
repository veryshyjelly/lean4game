//! Inventory labels, rendered statements and docstrings. Never change API lookup names.
use crate::{
    clean,
    editor::documentation,
    inventory_search::{Hit, Search},
    player::Checked,
    prose,
    terminal::inventory,
    workspace::Workspace,
};
use anyhow::{Context, Result};
use ratatui::{
    prelude::*,
    widgets::{Paragraph, Wrap},
};
use serde_json::Value;
use std::{collections::HashSet, time::Duration};

pub(crate) fn display_name(tile: &Value) -> &str {
    tile["displayName"]
        .as_str()
        .filter(|s| !s.is_empty())
        .or_else(|| tile["name"].as_str())
        .unwrap_or_default()
}

fn gloss(name: &str) -> &'static str {
    match name {
        "rfl" => "Close equal expressions",
        "rw" => "Rewrite using an equality",
        "induction" => "Prove a base case and a step",
        "exact" => "Give a proof of the goal",
        "have" => "Prove an intermediate fact",
        "intro" => "Introduce a hypothesis",
        "apply" => "Work backwards from a theorem",
        "cases" => "Split into cases",
        "simp" => "Simplify the goal",
        "constructor" => "Prove each part",
        "assumption" => "Use a matching hypothesis",
        _ => "",
    }
}
// Compute the namespace and collisions once for the whole inventory, before filtering.
fn formatter(c: &Checked) -> impl Fn(&str) -> String + '_ {
    let entries = inventory(c, false);
    let mut ns = c.data["statementName"]
        .as_str()
        .unwrap_or_default()
        .rsplit_once('.')
        .map(|(p, _)| p);
    if c.data["statementName"] == "[anonymous]" {
        let mut names = entries
            .iter()
            .filter(|(k, _)| *k == "theorem")
            .map(|(_, t)| {
                t["name"]
                    .as_str()
                    .and_then(|n| n.rsplit_once('.'))
                    .map(|(p, _)| p)
            });
        ns = names.next().flatten();
        if names.any(|p| p != ns) {
            ns = None;
        }
    }
    let reserved: HashSet<_> = entries
        .iter()
        .filter_map(|(_, t)| t["name"].as_str())
        .filter_map(|name| {
            let (prefix, short) = name.rsplit_once('.').unwrap_or(("", name));
            (Some(prefix) != ns).then_some(short)
        })
        .collect();
    move |text| {
        let Some(ns) = ns else { return text.into() };
        if text.contains(['"', '«']) {
            return text.into();
        }
        let delimiter = |ch: char| !ch.is_alphanumeric() && !"_'.!?".contains(ch);
        let conflicts: HashSet<_> = text
            .split(delimiter)
            .filter_map(|token| token.rsplit_once('.'))
            .filter_map(|(prefix, short)| (prefix != ns).then_some(short))
            .collect();
        let mut out = String::new();
        for part in text.split_inclusive(delimiter) {
            let token = part.trim_end_matches(delimiter);
            if let Some((prefix, short)) = token.rsplit_once('.')
                && prefix == ns
                && !short.is_empty()
                && !reserved.contains(short)
                && !conflicts.contains(short)
            {
                out.push_str(&part[prefix.len() + 1..]);
            } else {
                out.push_str(part);
            }
        }
        out
    }
}
pub(crate) fn summary<'a>(kind: &str, tile: &'a Value) -> &'a str {
    let text = tile["altTitle"].as_str().unwrap_or_default().trim();
    if kind == "tactic" && text.is_empty() {
        gloss(tile["name"].as_str().unwrap_or_default())
    } else {
        text
    }
}
pub struct View {
    pub selected: usize,
    pub count: usize,
    pub lines: Vec<Line<'static>>,
    pub targets: Vec<Option<usize>>,
    pub pick: Option<(usize, usize)>,
}
pub fn draw(c: &Checked, index: &Search, filter: &str, selected: usize, width: u16) -> View {
    let entries = index.items(c, filter);
    let ranked = !filter.trim().is_empty();
    let selected = selected.min(entries.len().saturating_sub(1));
    let count = entries.len();
    let mut content = vec![];
    let mut targets = vec![];
    let mut pick = None;
    let wrap = Wrap { trim: false };
    let statement = formatter(c);
    let mut group = "";
    for (
        i,
        Hit {
            kind,
            tile,
            excerpt,
        },
    ) in entries.into_iter().enumerate()
    {
        if !ranked && group != kind {
            if !group.is_empty() {
                content.push(Line::default());
                targets.push(None);
            }
            group = kind;
            content.push(Line::styled(
                format!("{}S", kind.to_uppercase()),
                Style::new().cyan().bold(),
            ));
            targets.push(None);
        }
        let selected = i == selected;
        let name = display_name(tile);
        let summary = summary(kind, tile);
        let style = if selected {
            Style::new().bold().black().on_cyan()
        } else if kind == "tactic" {
            Style::new().light_magenta()
        } else {
            Style::new().light_blue()
        };
        let mut row = Line::styled(
            format!("{} {}", if selected { "›" } else { " " }, clean(name)),
            style,
        );
        if ranked {
            row.push_span(Span::styled(format!("  {kind}"), Color::DarkGray));
        }
        let start = targets.len();
        let mut add = |line: Line<'static>| {
            let h = Paragraph::new(line.clone()).wrap(wrap).line_count(width);
            targets.extend(std::iter::repeat_n(Some(i), h));
            content.push(line);
        };
        if kind == "tactic" {
            if !summary.is_empty() {
                row.push_span(Span::styled(format!("  {}", clean(summary)), Color::Gray));
            }
            add(row);
        } else {
            add(row);
            if !summary.is_empty() {
                add(Line::styled(
                    format!("  {}", clean(&statement(summary))),
                    Color::Gray,
                ));
            }
        }
        if let Some(text) = excerpt {
            add(Line::styled(
                format!("  {}", clean(&text)),
                Color::LightYellow,
            ));
        }
        if selected {
            pick = Some((start, targets.len() - start));
        }
    }
    if count == 0 {
        let message = if index.loading() {
            "Searching documentation…"
        } else {
            "No available items match."
        };
        content.push(Line::styled(message, Color::DarkGray));
    }
    View {
        selected,
        count,
        lines: content,
        targets,
        pick,
    }
}
pub async fn detail(
    ws: &Workspace,
    c: &Checked,
    index: &Search,
    filter: &str,
    selected: usize,
) -> Result<Vec<Line<'static>>> {
    let Hit {
        kind, tile: item, ..
    } = index
        .items(c, filter)
        .into_iter()
        .nth(selected)
        .context("No item")?;
    let id = item["name"].as_str().unwrap();
    let fetched;
    let doc = if let Some(doc) = index.doc(kind, id) {
        doc
    } else {
        fetched =
            tokio::time::timeout(Duration::from_secs(2), documentation(ws, kind, id)).await??;
        &fetched
    };
    let name = display_name(item);
    let mut lines = vec![Line::styled(clean(name), Style::new().cyan().bold())];
    if let Some(signature) = doc["statement"].as_str().filter(|s| !s.is_empty()) {
        lines.push(Line::default());
        lines.extend(
            clean(&formatter(c)(signature))
                .lines()
                .map(|s| Line::styled(s.to_owned(), Color::LightMagenta)),
        );
    }
    if let Some(text) = doc["content"].as_str() {
        lines.push(Line::default());
        lines.extend(prose::render(text));
    }
    Ok(lines)
}
