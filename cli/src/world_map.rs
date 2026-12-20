//! Layered world map. Positions are terminal cells, never UTF-8 byte offsets.
use crate::{progress::Progress, workspace::Manifest};
use ratatui::{
    prelude::*,
    widgets::{Paragraph, Wrap},
};
use std::collections::{BTreeMap, HashMap, HashSet};

// Keep stable indices for selection even when a layer is reordered on screen.
pub fn order(m: &Manifest) -> Vec<&str> {
    let ids: Vec<_> = m
        .files
        .iter()
        .filter(|f| f.level == 1)
        .map(|f| f.world.as_str())
        .collect();
    let mut degree: HashMap<_, usize> = ids.iter().map(|&id| (id, 0)).collect();
    let mut children: HashMap<&str, Vec<&str>> = HashMap::new();
    let mut seen = HashSet::new();
    for (a, b) in &m.edges {
        if seen.insert((a, b))
            && let Some(n) = degree.get_mut(b.as_str())
        {
            *n += 1;
            children.entry(a).or_default().push(b);
        }
    }
    let mut queue: Vec<_> = ids.iter().copied().filter(|id| degree[id] == 0).collect();
    let mut i = 0;
    while i < queue.len() {
        for &child in children.get(queue[i]).into_iter().flatten() {
            let n = degree.get_mut(child).unwrap();
            *n -= 1;
            if *n == 0 {
                queue.push(child);
            }
        }
        i += 1;
    }
    queue.extend(ids.into_iter().filter(|id| degree[id] > 0));
    queue
}

struct Node<'a> {
    name: &'a str,
    score: String,
    marker: String,
    style: Style,
    parents: Vec<usize>,
}
#[derive(Default)]
pub struct Map {
    pub lines: Vec<Line<'static>>,
    pub focused: bool,
    hits: Vec<(usize, Rect)>,
}
impl Map {
    pub fn hit(&self, x: u16, y: u16) -> Option<usize> {
        self.hits
            .iter()
            .find(|(_, r)| r.contains(Position::new(x, y)))
            .map(|(i, _)| *i)
    }
    pub fn bounds(&self, i: usize) -> Rect {
        self.hits
            .iter()
            .find(|(id, _)| *id == i)
            .map(|(_, r)| *r)
            .unwrap_or_default()
    }
    pub fn step(&self, i: usize, key: &str) -> usize {
        let backward = matches!(key, "left" | "up");
        if self.focused {
            return if backward {
                i.saturating_sub(1)
            } else {
                (i + 1).min(self.hits.len().saturating_sub(1))
            };
        }
        let at = self.bounds(i);
        let center = |r: Rect| r.x + r.width / 2;
        self.hits
            .iter()
            .filter(|(_, r)| match key {
                "left" => r.y == at.y && center(*r) < center(at),
                "right" => r.y == at.y && center(*r) > center(at),
                "up" => r.y < at.y,
                _ => r.y > at.y,
            })
            .min_by_key(|(_, r)| (r.y.abs_diff(at.y), center(*r).abs_diff(center(at))))
            .map_or(i, |(id, _)| *id)
    }
}

// A row can fan out OR merge. Overlapping unrelated spans would invent a
// prerequisite; reject that layout instead of drawing a false junction.
fn track(width: usize, edges: &[(usize, usize)], merge: bool) -> Option<Line<'static>> {
    const WIRE: [char; 16] = [
        ' ', '╵', '╶', '└', '╷', '│', '┌', '├', '╴', '┘', '─', '┴', '┐', '┤', '┬', '┼',
    ];
    let mut groups = BTreeMap::new();
    for &(a, b) in edges {
        let (x, y) = if merge { (b, a) } else { (a, b) };
        groups.entry(x).or_insert_with(Vec::new).push(y);
    }
    let mut cells = vec![0usize; width];
    for (x, ends) in groups {
        let lo = x.min(*ends.iter().min()?);
        let hi = x.max(*ends.iter().max()?);
        if cells[lo..=hi].iter().any(|&c| c != 0) {
            return None;
        }
        cells[x] |= if merge { 4 } else { 1 };
        for y in ends {
            cells[y] |= if merge { 1 } else { 4 };
        }
        for j in lo..hi {
            cells[j] |= 2;
            cells[j + 1] |= 8;
        }
    }
    let row: String = cells.into_iter().map(|bits| WIRE[bits]).collect();
    Some(Line::styled(row.trim_end().to_owned(), Color::DarkGray))
}
fn connect(width: usize, edges: &[(usize, usize)]) -> Option<Vec<Line<'static>>> {
    for merge in [false, true] {
        if let Some(row) = track(width, edges, merge) {
            return Some(vec![row]);
        }
    }
    let mut fork = Vec::new();
    let mut join = Vec::new();
    for &(a, b) in edges {
        let via = if edges.iter().filter(|e| e.1 == b).count() > 1 {
            (a + b).div_ceil(2)
        } else {
            b
        };
        fork.push((a, via));
        join.push((via, b));
    }
    Some(vec![
        track(width, &fork, false)?,
        track(width, &join, true)?,
    ])
}

fn diagram(
    nodes: &[Node],
    ids: &[usize],
    focus: Option<usize>,
    width: usize,
    compact: bool,
) -> Option<Map> {
    if ids.len() > 100 {
        return None;
    }
    let mut map = Map::default();
    let mut layers: Vec<Vec<usize>> = vec![];
    let mut links: Vec<Vec<(usize, usize)>> = vec![];
    let mut ranks: HashMap<usize, usize> = HashMap::new();
    let mut long = Vec::new();
    for &i in ids {
        let parents = match focus {
            Some(f) if i != f && nodes[i].parents.contains(&f) => vec![f],
            Some(f) if i != f => vec![],
            _ => nodes[i].parents.clone(),
        };
        let mut rank = 0;
        for p in &parents {
            rank = rank.max(*ranks.get(p)? + 1);
        }
        ranks.insert(i, rank);
        if rank == layers.len() {
            layers.push(vec![]);
            links.push(vec![]);
        }
        layers[rank].push(i);
        for p in parents {
            if ranks[&p] + 1 == rank {
                links[rank].push((p, i));
            } else {
                long.push((p, i));
            }
        }
    }
    // Each long edge has a dedicated vertical lane outside the labels.
    let margin = long.len() * 2;
    let free = width.checked_sub(2 * margin)?;
    let mut x: HashMap<usize, usize> = HashMap::new();
    for (j, &(p, q)) in long.iter().enumerate() {
        let lane = nodes.len() + j;
        x.insert(lane, 1 + 2 * j);
        let mut prev = p;
        for r in ranks[&p] + 1..ranks[&q] {
            layers[r].push(lane);
            links[r].push((prev, lane));
            prev = lane;
        }
        links[ranks[&q]].push((prev, q));
    }
    let labels = |n: &Node| {
        if compact {
            [n.name.to_owned(), format!("{} {}", n.marker, n.score)]
        } else {
            [format!("{} {}", n.marker, n.name), n.score.clone()]
        }
    };
    for (rank, layer) in layers.iter_mut().enumerate() {
        let links = &links[rank];
        let mut real: Vec<_> = layer.iter().copied().filter(|&i| i < nodes.len()).collect();
        real.sort_by_key(|&id| {
            let from = links.iter().filter(|e| e.1 == id).map(|e| x[&e.0]);
            from.clone().sum::<usize>() / from.count().max(1)
        });
        let sizes: Vec<_> = real
            .iter()
            .map(|&i| {
                labels(&nodes[i])
                    .iter()
                    .map(|s| Line::raw(s.as_str()).width())
                    .max()
                    .unwrap()
            })
            .collect();
        let space = free.checked_sub(sizes.iter().sum())?;
        let count = real.len();
        if space < count {
            return None;
        }
        let even = sizes.iter().all(|s| *s < free / count);
        let mut left = margin;
        for (j, &id) in real.iter().enumerate() {
            let slot = if even {
                free * (j + 1) / count - free * j / count
            } else {
                sizes[j] + space * (j + 1) / count - space * j / count
            };
            x.insert(id, left + slot / 2);
            left += slot;
        }
        layer.sort_by_key(|id| x[id]);
        if rank > 0 {
            let edges: Vec<_> = links.iter().map(|(a, b)| (x[a], x[b])).collect();
            map.lines.extend(connect(width, &edges)?);
        }
        for row in 0..2 {
            let mut line = Line::default();
            for &id in layer.iter() {
                let span = if let Some(n) = nodes.get(id) {
                    Span::styled(labels(n)[row].clone(), n.style)
                } else {
                    Span::styled("│", Color::DarkGray)
                };
                let size = span.width();
                let left = x[&id].checked_sub(size / 2)?;
                if left + size > width {
                    return None;
                }
                line.push_span(" ".repeat(left.checked_sub(line.width())?));
                line.push_span(span);
                if row == 0 && id < nodes.len() {
                    let size = labels(&nodes[id])
                        .iter()
                        .map(|s| Line::raw(s.as_str()).width())
                        .max()?;
                    map.hits.push((
                        id,
                        Rect::new(
                            (x[&id] - size / 2) as u16,
                            map.lines.len() as u16,
                            size as u16,
                            2,
                        ),
                    ));
                }
            }
            map.lines.push(line);
        }
    }
    Some(map)
}

pub fn draw(m: &Manifest, progress: &Progress, active: &str, selected: usize, width: u16) -> Map {
    let ids = order(m);
    let index: HashMap<_, _> = ids.iter().enumerate().map(|(i, &w)| (w, i)).collect();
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
            let (cursor, style) = if selected == i {
                ("›", Style::new().bold().black().on_cyan())
            } else {
                (" ", Style::new().fg(color))
            };
            Node {
                name,
                score: format!("{solved}/{total}"),
                marker: format!("{cursor} {icon}"),
                style,
                parents: vec![],
            }
        })
        .collect();
    let mut complete = true;
    for (a, b) in &m.edges {
        if let (Some(&p), Some(&q)) = (index.get(a.as_str()), index.get(b.as_str())) {
            if !nodes[q].parents.contains(&p) {
                nodes[q].parents.push(p);
            }
        } else {
            complete = false;
        }
    }
    let render = |ids: &[usize], focus| {
        [false, true]
            .into_iter()
            .find_map(|compact| diagram(&nodes, ids, focus, width as usize, compact))
    };
    let all: Vec<_> = (0..ids.len()).collect();
    if complete && let Some(map) = render(&all, None) {
        return map;
    }
    let Some(current) = nodes.get(selected) else {
        return Map::default();
    };
    let parents = &current.parents;
    let children: Vec<_> = all
        .iter()
        .copied()
        .filter(|&i| nodes[i].parents.contains(&selected))
        .collect();
    let local: Vec<_> = parents
        .iter()
        .copied()
        .chain([selected])
        .chain(children.iter().copied())
        .collect();
    let mut map = Map::default();
    let group = |map: &mut Map, heading: &str, group: &[usize]| {
        if group.is_empty() {
            return;
        }
        if !map.lines.is_empty() {
            map.lines.push(Line::default());
        }
        map.lines
            .push(Line::styled(heading.to_owned(), Color::Cyan));
        let mut y = Paragraph::new(map.lines.clone())
            .wrap(Wrap { trim: false })
            .line_count(width);
        for &i in group {
            let n = &nodes[i];
            let text = Line::styled(format!("{} {}  {}", n.marker, n.name, n.score), n.style);

            let h = Paragraph::new(text.clone())
                .wrap(Wrap { trim: false })
                .line_count(width);
            map.hits.push((i, Rect::new(0, y as u16, width, h as u16)));
            map.lines.push(text);
            y += h;
        }
    };
    if local.len() > 1
        && let Some(small) = render(&local, Some(selected))
    {
        map = small;
    } else {
        group(&mut map, "↑ Requires", parents);
        group(&mut map, "Selected", &[selected]);
        group(&mut map, "↓ Leads to", &children);
    }
    let others: Vec<_> = all.into_iter().filter(|i| !local.contains(i)).collect();
    group(&mut map, "Other worlds", &others);
    map.focused = true;
    map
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
            assert_eq!(map.hits.len(), 9);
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
            for &(i, r) in &map.hits {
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
            assert_eq!(map.hits.len(), 8);
            assert!(map.lines.iter().any(|l| l.to_string() == "Other worlds"));
            for &(id, r) in &map.hits {
                assert_eq!(map.hit(r.x, r.y), Some(id));
            }
        }
    }
}
