//! Read-only projection of the last checked document. Cursor movement never calls Lean.
use crate::{clean, language::cursor, player::Checked};
use lean4game_core::{Goal, Hyp, Point, TacticFrame};
use ratatui::prelude::*;
use std::cmp::Reverse;

struct Node {
    frame: usize,
    start: Point,
    stop: Point,
    label: String,
    parent: Option<usize>,
    depth: usize,
}

#[derive(Default)]
pub struct Inspector {
    nodes: Vec<Node>,
    selected: Option<usize>,
    pub outline: bool,
    pin: Option<Vec<Line<'static>>>,
}

fn range(c: &Checked, f: &TacticFrame) -> Option<(Point, Point)> {
    let start = c.document.source_point(f.start)?;
    let stop = c.document.source_point(f.stop)?;
    (start < stop).then_some((start, stop))
}

// Prefer the innermost tactic on the cursor's line, including its indentation
// and end-of-line caret. In a blank gap use the next tactic's input state.
// Outside the proof (question, EOF) leave the normal current state visible.
fn locate(ranges: impl Iterator<Item = (usize, Point, Point)>, pos: Point) -> Option<usize> {
    let mut active = None;
    let mut next = None;
    let mut first = None;
    let mut trailing = None;
    for (i, start, stop) in ranges {
        first = Some(first.map_or(start, |p: Point| p.min(start)));
        if start <= pos && pos <= stop {
            let rank = (start, Reverse(stop), Reverse(i));
            if active.is_none_or(|prev| rank > prev) {
                active = Some(rank);
            }
        } else if stop.0 == pos.0 {
            // Trailing whitespace after a tactic belongs to this line, not the next one.
            let rank = (stop, start, Reverse(i));
            if trailing.is_none_or(|prev| rank > prev) {
                trailing = Some(rank);
            }
        } else if start > pos {
            let rank = (start, Reverse(stop), i);
            if next.is_none_or(|prev| rank < prev) {
                next = Some(rank);
            }
        }
    }
    if pos.0 < first?.0 {
        return None;
    }
    if active.is_none_or(|(p, _, _)| p.0 < pos.0) {
        if let Some((_, _, i)) = trailing {
            return Some(i.0);
        }
        if let Some((start, _, i)) = next
            && active.is_none_or(|(_, end, _)| start < end.0)
        {
            return Some(i);
        }
    }
    active.map(|(_, _, i)| i.0)
}

pub fn local_goal(c: &Checked, pos: Point) -> Option<&Goal> {
    let trace = c.result.trace.as_ref()?;
    let idx = locate(
        trace.frames.iter().enumerate().filter_map(|(i, f)| {
            let (start, stop) = range(c, f)?;
            Some((i, start, stop))
        }),
        pos,
    )?;
    trace.goals.get(*trace.frames[idx].before.first()?)
}

impl Inspector {
    pub fn update(&mut self, c: &Checked, point: Option<Point>) {
        self.nodes.clear();
        self.selected = None;
        let Some(trace) = &c.result.trace else { return };
        let rows: Vec<_> = c.text.split('\n').collect();
        for (frame, f) in trace.frames.iter().enumerate() {
            let Some((start, stop)) = range(c, f) else {
                continue;
            };
            if f.before
                .iter()
                .chain(&f.after)
                .any(|&id| id >= trace.goals.len())
            {
                continue;
            }
            let Some((_, tail)) = rows.get(start.0).and_then(|line| cursor(line, 0, start.1))
            else {
                continue;
            };
            let label = if start.0 == stop.0 {
                let Some((head, _)) = cursor(tail, 0, stop.1 - start.1) else {
                    continue;
                };
                head
            } else {
                tail
            };
            self.nodes.push(Node {
                frame,
                start,
                stop,
                label: clean(label.trim()),
                parent: None,
                depth: 0,
            });
        }
        self.nodes.sort_by_key(|n| (n.start, Reverse(n.stop)));
        self.nodes.dedup_by_key(|n| (n.start, n.stop));
        let mut stack = Vec::<usize>::new();
        for i in 0..self.nodes.len() {
            while stack
                .last()
                .is_some_and(|&j| self.nodes[j].stop < self.nodes[i].stop)
            {
                stack.pop();
            }
            self.nodes[i].parent = stack.last().copied();
            self.nodes[i].depth = stack.len();
            stack.push(i);
        }
        if let Some(p) = point {
            self.follow(p);
        }
    }
    pub fn follow(&mut self, pos: Point) -> bool {
        let selected = locate(
            self.nodes
                .iter()
                .enumerate()
                .map(|(i, n)| (i, n.start, n.stop)),
            pos,
        );
        let changed = self.selected != selected;
        self.selected = selected;
        changed
    }
    pub fn step(&mut self, forward: bool) {
        let len = self.nodes.len();
        if len > 0 {
            self.selected = Some(match (self.selected, forward) {
                (None, true) => 0,
                (None, false) => len - 1,
                (Some(i), true) => (i + 1).min(len - 1),
                (Some(i), false) => i.saturating_sub(1),
            });
        }
    }
    pub fn active<'a>(&self, c: &'a Checked) -> Vec<&'a Goal> {
        if let Some(i) = self.selected
            && let Some(trace) = &c.result.trace
        {
            return trace.frames[self.nodes[i].frame]
                .before
                .iter()
                .map(|&id| &trace.goals[id])
                .collect();
        }
        c.result
            .current()
            .map(|(_, s)| s.goals.iter().collect())
            .unwrap_or_default()
    }
    pub fn toggle_pin(&mut self, c: &Checked) {
        if self.pin.take().is_none() {
            let goals = self.active(c);
            if goals.is_empty() {
                return;
            }
            let title = self.selected.map_or("PINNED · snapshot".to_owned(), |i| {
                format!("PINNED · line {} · snapshot", self.nodes[i].start.0 + 1)
            });
            let mut lines = vec![Line::styled(title, Color::Cyan)];
            show_goals(&mut lines, &goals, false);
            self.pin = Some(lines);
        }
    }
    pub fn draw(&self, c: &Checked) -> Vec<Line<'static>> {
        let mut out = vec![];
        let active = self.active(c);
        if let Some(i) = self.selected
            && let Some(trace) = &c.result.trace
        {
            let n = &self.nodes[i];
            let frame = &trace.frames[n.frame];
            push(
                &mut out,
                format!("L{} · {}", n.start.0 + 1, n.label),
                Color::LightBlue,
            );
            let failed = c.result.steps.iter().flat_map(|s| &s.diagnostics).any(|d| {
                d.severity == 1
                    && c.document
                        .position(d)
                        .is_some_and(|p| n.start <= p && p <= n.stop)
            });
            let changed = !failed && n.label != "by" && frame.before != frame.after;
            let after: Vec<_> = frame.after.iter().map(|&id| &trace.goals[id]).collect();
            let rewrite =
                changed && active.len() == 1 && after.len() == 1 && active[0].ty != after[0].ty;
            show_goals(&mut out, &active, rewrite);
            if changed {
                if !frame.after.is_empty() && frame.before.get(1..) == Some(frame.after.as_slice())
                {
                    push(&mut out, "✓ First goal solved".into(), Color::Green);
                } else {
                    changes(&mut out, &active, &after);
                }
            }
            if let Some(parent) = n.parent {
                let outer = &self.nodes[parent];
                let before = &trace.frames[outer.frame].before;
                if let Some(&id) = before.first() {
                    push(
                        &mut out,
                        format!("\nENCLOSING · L{} · {}", outer.start.0 + 1, outer.label),
                        Color::Cyan,
                    );
                    push(&mut out, format!("⊢ {}", trace.goals[id].ty), Color::Yellow);
                }
            }
        } else {
            show_goals(&mut out, &active, false);
            if active.is_empty() && c.result.solved() {
                push(&mut out, "✓ No goals".into(), Color::Green);
            }
            if !self.nodes.is_empty() {
                push(
                    &mut out,
                    "[ / ] Inspect tactics · o Outline".into(),
                    Color::DarkGray,
                );
            }
        }
        for d in c.result.steps.iter().flat_map(|s| &s.diagnostics) {
            let loc = c
                .document
                .position(d)
                .map(|(l, k)| format!(" · {}:{}", l + 1, k + 1))
                .unwrap_or_default();
            let (kind, color) = match d.severity {
                1 => ("Error", Color::LightRed),
                2 => ("Warning", Color::Yellow),
                _ => ("Note", Color::Blue),
            };
            push(&mut out, format!("\n{kind}{loc}\n{}", d.message), color);
        }
        if let Some(lines) = &self.pin {
            out.push(Line::default());
            out.extend(lines.iter().cloned());
        }
        if self.outline {
            push(&mut out, "\nPROOF OUTLINE".into(), Color::Cyan);
            for (i, n) in self.nodes.iter().enumerate() {
                let selected = Some(i) == self.selected;
                let marker = if selected { "›" } else { " " };
                let indent = "  ".repeat(n.depth);
                push(
                    &mut out,
                    format!("{marker} {:>3} {indent}{}", n.start.0 + 1, n.label),
                    if selected { Color::Cyan } else { Color::Gray },
                );
            }
            if self.nodes.is_empty() {
                // Older servers have only grouped steps. Preserve their source indentation.
                for (i, s) in c.result.steps.iter().enumerate().skip(1) {
                    let prefix = format!("{i}. ");
                    let width = prefix.len();
                    for (row, line) in clean(&s.tactic).split('\n').enumerate() {
                        let label = if row == 0 { prefix.as_str() } else { "" };
                        out.push(Line::styled(
                            format!("{label:width$}{line}"),
                            Color::LightBlue,
                        ));
                    }
                }
            }
        }
        out
    }
}

fn push(out: &mut Vec<Line<'static>>, text: String, color: Color) {
    out.extend(
        clean(&text)
            .lines()
            .map(|s| Line::styled(s.to_owned(), color)),
    );
}
fn hyp(h: &Hyp, names: &[String]) -> String {
    let value = h
        .value
        .as_ref()
        .map(|v| format!(" := {v}"))
        .unwrap_or_default();
    format!("{} : {}{value}", names.join(" "), h.ty)
}
fn show_goals(out: &mut Vec<Line<'static>>, goals: &[&Goal], rewrite: bool) {
    for (i, g) in goals.iter().enumerate() {
        if let Some(name) = &g.name {
            push(out, format!("case {name}"), Color::Cyan);
        } else if goals.len() > 1 {
            push(
                out,
                format!("Goal {} / {}", i + 1, goals.len()),
                Color::Cyan,
            );
        }
        for h in &g.hyps {
            if i == 0 || !goals[0].hyps.contains(h) {
                push(out, format!("  {}", hyp(h, &h.names)), Color::Reset);
            }
        }
        if rewrite {
            push(out, format!("− ⊢ {}", g.ty), Color::LightRed);
        } else {
            push(out, format!("⊢ {}", g.ty), Color::Yellow);
        }
    }
}
// Lean groups adjacent hypotheses of the same type. Compare names within
// bundles so turning `h : P` into `h p : P` only marks `p` as new.
fn diff_hyps(out: &mut Vec<Line<'static>>, from: &Goal, other: &Goal, sign: &str, color: Color) {
    for h in &from.hyps {
        let names: Vec<_> = h
            .names
            .iter()
            .filter(|name| {
                !other
                    .hyps
                    .iter()
                    .any(|x| x.ty == h.ty && x.value == h.value && x.names.contains(name))
            })
            .cloned()
            .collect();
        if !names.is_empty() {
            push(out, format!("{sign} {}", hyp(h, &names)), color);
        }
    }
}
fn changes(out: &mut Vec<Line<'static>>, before: &[&Goal], after: &[&Goal]) {
    let Some(first) = before.first() else { return };
    if after.is_empty() {
        push(out, "✓ No goals".into(), Color::Green);
    } else if before.len() > 1 {
        // A tactic can reorder or transform several targets. Don't guess a pairing.
        push(out, "\nRESULT".into(), Color::Cyan);
        show_goals(out, after, false);
    } else {
        push(out, "\nRESULT".into(), Color::Cyan);
        for g in after {
            if let Some(name) = &g.name {
                push(out, format!("case {name}"), Color::Cyan);
            }
            diff_hyps(out, first, g, "−", Color::LightRed);
            diff_hyps(out, g, first, "+", Color::Green);
            if after.len() > 1 || first.ty != g.ty {
                push(out, format!("+ ⊢ {}", g.ty), Color::Green);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn choose_innermost_even_on_indentation_and_trailing_spaces() {
        let ranges = [
            (0, (2, 0), (6, 8)),
            (1, (3, 2), (4, 11)),
            (2, (4, 4), (4, 11)),
            (3, (6, 2), (6, 8)),
        ];
        for (pos, want) in [
            ((1, 0), None),
            ((2, 1), Some(0)),
            ((3, 3), Some(1)),
            ((4, 0), Some(2)),
            ((4, 11), Some(2)),
            ((4, 14), Some(2)),
            ((5, 0), Some(3)),
            ((7, 0), None),
        ] {
            assert_eq!(locate(ranges.into_iter(), pos), want, "{pos:?}");
        }
    }
    #[test]
    fn diff_ignores_regrouping_of_hypotheses() {
        let goal = |names: Vec<&str>| -> Goal {
            serde_json::from_value(serde_json::json!({
                "hyps":[{"names":names,"type":"x = y"}], "type":"T", "hints":[]
            }))
            .unwrap()
        };
        let mut out = vec![];
        changes(&mut out, &[&goal(vec!["h"])], &[&goal(vec!["h", "p"])]);
        assert_eq!(
            out.iter().map(ToString::to_string).collect::<Vec<_>>(),
            ["", "RESULT", "+ p : x = y"]
        );
    }
}
