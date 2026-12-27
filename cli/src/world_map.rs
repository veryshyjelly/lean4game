//! World prerequisites and unlocks, drawn with the same graph as the game map.
use crate::{
    graph::{self, Map, Node},
    progress::Progress,
    workspace::Manifest,
};
use ratatui::prelude::*;

fn edges(m: &Manifest) -> Vec<(&str, &str)> {
    m.edges
        .iter()
        .map(|(a, b)| (a.as_str(), b.as_str()))
        .collect()
}

pub fn order(m: &Manifest) -> Vec<&str> {
    let ids = m
        .files
        .iter()
        .filter(|f| f.level == 1)
        .map(|f| f.world.as_str())
        .collect();
    graph::order(ids, &edges(m))
}

impl Map {
    pub fn legend(&self, width: u16) -> Line<'static> {
        let mut legend = Line::raw("✓ Done   ◉ Active   ◇ Open   ○ Locked");
        let crossing = Span::raw("   ╳ No join");
        if legend.width() + crossing.width() <= width as usize
            && self
                .lines
                .iter()
                .flat_map(|l| &l.spans)
                .any(|s| s.content.contains('╳'))
        {
            legend.push_span(crossing);
        }
        legend.dark_gray().centered()
    }
}

pub fn draw(m: &Manifest, progress: &Progress, active: &str, selected: usize, width: u16) -> Map {
    let ids = order(m);
    let mut nodes: Vec<_> = ids
        .iter()
        .enumerate()
        .map(|(i, &name)| {
            let mut levels = m.files.iter().filter(|f| f.world == name);
            let total = levels.clone().count();
            let solved = levels.clone().filter(|f| progress.done(f)).count();
            let locked = !levels.any(|f| progress.available(m, f));
            let (icon, color) = if solved == total {
                ("✓", Color::Green)
            } else if locked {
                ("○", Color::DarkGray)
            } else if name == active {
                ("◉", Color::Cyan)
            } else {
                ("◇", Color::LightBlue)
            };
            Node::new(
                name,
                format!("{solved}/{total}"),
                icon,
                color,
                selected == i,
            )
        })
        .collect();
    graph::draw(
        &mut nodes,
        &edges(m),
        selected,
        width,
        ["↑ Requires", "↓ Leads to", "Other worlds"],
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    fn example(ids: &[&str], edges: &[(&str, &str)]) -> (Manifest, Progress) {
        let files: Vec<_> = ids
            .iter()
            .map(|world| json!({"world":world,"path":world,"level":1}))
            .collect();
        let m=serde_json::from_value(json!({"version":2,"game":"game","server":"http://localhost","files":files,"edges":edges})).unwrap();
        (m, serde_json::from_value(json!({"data":{}})).unwrap())
    }
    #[test]
    fn nng_graph_is_connected_even_in_a_split_pane() {
        let (m, p) = example(
            &[
                "Tutorial",
                "Power",
                "Multiplication",
                "LessOrEqual",
                "Implication",
                "Algorithm",
                "AdvMultiplication",
                "AdvAddition",
                "Addition",
            ],
            &[
                ("Algorithm", "AdvAddition"),
                ("Implication", "Algorithm"),
                ("AdvAddition", "LessOrEqual"),
                ("Tutorial", "Addition"),
                ("Multiplication", "Power"),
                ("LessOrEqual", "AdvMultiplication"),
                ("Multiplication", "AdvMultiplication"),
                ("Addition", "Multiplication"),
                ("Addition", "Implication"),
            ],
        );
        for width in [36, 46, 58, 80] {
            let map = draw(&m, &p, "Tutorial", 2, width);
            assert!(!map.focused, "width {width}");
            assert_eq!(map.hits().len(), 9);
            assert_eq!(map.step(2, "right"), 3);
            assert_eq!(map.step(2, "up"), 1);
            assert!(map.lines.iter().any(|l| l.to_string().contains('┴')));
            let last = map.bounds(8);
            let join = map.lines[last.y as usize - 1].to_string();
            assert_eq!(join.chars().nth(1), Some('└'));
            assert_eq!(
                join.chars().nth((last.x + last.width / 2) as usize),
                Some('┤')
            );
            assert!(map.lines.iter().all(|l| l.width() <= width as usize));
            for &(i, r) in map.hits() {
                assert_eq!(map.hit(r.x + r.width / 2, r.y), Some(i));
                assert_eq!(map.hit(r.x + r.width / 2, r.y + 1), Some(i));
            }
        }
    }
    #[test]
    fn unicode_diamond_and_long_edge() {
        let (m, p) = example(
            &["Join", "End", "右", "左", "Start"],
            &[
                ("Start", "左"),
                ("Start", "右"),
                ("右", "Join"),
                ("左", "Join"),
                ("Join", "End"),
                ("Start", "End"),
            ],
        );
        assert_eq!(order(&m), ["Start", "左", "右", "Join", "End"]);
        for width in [22, 64] {
            let map = draw(&m, &p, "Start", 1, width);
            assert!(!map.focused);
            assert!(map.lines.iter().any(|l| l.to_string().contains('┬')));
            assert_eq!(map.step(1, "right"), 2);
            assert_eq!(map.step(1, "left"), 1);
            assert_eq!(map.step(1, "down"), 3);
            assert_eq!(map.step(1, "up"), 0);
        }
    }
    #[test]
    fn logic_keeps_the_full_graph_in_a_split_pane() {
        // Use the generated manifest: IffTactic needs both NotTactic and
        // OrTactic in addition to the long edge from IffIntro.
        let (m, p) = example(
            &[
                "OrTactic",
                "OrIntro",
                "NotTactic",
                "NotIntro",
                "ImpTactic",
                "ImpIntro",
                "IffTactic",
                "IffIntro",
                "AndTactic",
                "AndIntro",
            ],
            &[
                ("ImpIntro", "IffIntro"),
                ("ImpTactic", "NotTactic"),
                ("NotIntro", "NotTactic"),
                ("ImpIntro", "OrIntro"),
                ("AndIntro", "AndTactic"),
                ("AndTactic", "ImpTactic"),
                ("ImpIntro", "ImpTactic"),
                ("IffIntro", "IffTactic"),
                ("NotTactic", "IffTactic"),
                ("OrTactic", "IffTactic"),
                ("OrIntro", "OrTactic"),
                ("ImpTactic", "OrTactic"),
                ("ImpIntro", "NotIntro"),
                ("AndIntro", "ImpIntro"),
            ],
        );
        for width in 40..=100 {
            let map = draw(&m, &p, "AndIntro", 0, width);
            let rows: Vec<_> = map.lines.iter().map(ToString::to_string).collect();
            assert!(!map.focused, "width {width}:\n{}", rows.join("\n"));
            assert!(map.lines.iter().all(|l| l.width() <= width as usize));
            assert_eq!(map.hits().len(), 10);
            assert!(map.legend(width).width() <= width as usize);
            if width == 74 {
                assert!(map.legend(width).to_string().contains("╳ No join"));
            }
            for ((_, a), (_, b)) in map.hits().iter().zip(map.hits().iter().skip(1)) {
                if a.y == b.y {
                    assert!(a.right() < b.x, "width {width}: {}", rows[a.y as usize]);
                }
            }
            for (i, name) in order(&m).iter().enumerate() {
                let r = map.bounds(i);
                assert!(rows[r.y as usize].contains(name));
                for y in r.y..r.bottom() {
                    assert_eq!(map.hit(r.x + r.width / 2, y), Some(i));
                }
            }
        }
    }
    #[test]
    fn narrow_focus_keeps_every_world_reachable() {
        let (m, p) = example(
            &["Root", "Other", "A", "B", "C", "D", "E", "Last"],
            &[
                ("Root", "A"),
                ("Root", "B"),
                ("Root", "C"),
                ("A", "D"),
                ("B", "D"),
                ("B", "E"),
                ("C", "E"),
                ("D", "Last"),
                ("E", "Last"),
            ],
        );
        for i in 0..8 {
            let map = draw(&m, &p, "Root", i, 15);
            assert!(map.focused);
            assert_eq!(map.hits().len(), 8);
            assert!(map.lines.iter().any(|l| l.to_string() == "Other worlds"));
            for &(id, r) in map.hits() {
                assert_eq!(map.hit(r.x, r.y), Some(id));
            }
        }
    }
}
