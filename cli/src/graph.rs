//! Shared layered graph layout and navigation. All dimensions are terminal cells.
use ratatui::{
    prelude::*,
    widgets::{Paragraph, Wrap},
};
use std::collections::{BTreeMap, HashMap, HashSet};

// Keep stable indices even when a layer is reordered on screen.
pub fn order<'a>(ids: Vec<&'a str>, edges: &[(&'a str, &'a str)]) -> Vec<&'a str> {
    let mut degree: HashMap<_, usize> = ids.iter().map(|&id| (id, 0)).collect();
    let mut children: HashMap<&str, Vec<&str>> = HashMap::new();
    let mut seen = HashSet::new();
    for &(a, b) in edges {
        if seen.insert((a, b))
            && let Some(n) = degree.get_mut(b)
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

pub struct Node<'a> {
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
    paths: Vec<(usize, usize)>,
}
impl Map {
    // Use the same wrapped row heights for the fallback list and its mouse hits.
    pub fn group(&mut self, heading: &str, nodes: &[Node], group: &[usize], width: u16) {
        if group.is_empty() {
            return;
        }
        if !heading.is_empty() {
            if !self.lines.is_empty() {
                self.lines.push(Line::default());
            }
            self.lines
                .push(Line::styled(heading.to_owned(), Color::Cyan));
        }
        let mut y = Paragraph::new(self.lines.clone())
            .wrap(Wrap { trim: false })
            .line_count(width);
        for &i in group {
            let n = &nodes[i];
            let text = Line::styled(format!("{} {}  {}", n.marker, n.name, n.score), n.style);

            let h = Paragraph::new(text.clone())
                .wrap(Wrap { trim: false })
                .line_count(width);
            self.hits.push((i, Rect::new(0, y as u16, width, h as u16)));
            self.lines.push(text);
            y += h;
        }
    }
    #[cfg(test)]
    pub fn hits(&self) -> &[(usize, Rect)] {
        &self.hits
    }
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
            // A nearby node may belong to a different branch. Prefer actual
            // edges vertically, then fall back to the nearest row at a leaf.
            .min_by_key(|(id, r)| {
                let connected = match key {
                    "up" => self.paths.contains(&(*id, i)),
                    "down" => self.paths.contains(&(i, *id)),
                    _ => false,
                };
                (
                    !connected,
                    r.y.abs_diff(at.y),
                    center(*r).abs_diff(center(at)),
                )
            })
            .map_or(i, |(id, _)| *id)
    }
}

// A row can fan out OR merge. Overlapping unrelated spans would invent a
// prerequisite; reject that layout instead of drawing a false junction.
fn track(
    width: usize,
    edges: &[(usize, usize)],
    merge: bool,
    through: impl IntoIterator<Item = usize>,
) -> Option<Line<'static>> {
    const WIRE: [char; 17] = [
        ' ', '╵', '╶', '└', '╷', '│', '┌', '├', '╴', '┘', '─', '┴', '┐', '┤', '┬', '┼', '╳',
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
    // A through wire may cross a straight horizontal, never a turn or a tap.
    for x in through {
        cells[x] = match cells[x] {
            0 => 5,   // │
            10 => 16, // ╳ (independent paths, unlike ┼)
            _ => return None,
        };
    }
    let row: String = cells.into_iter().map(|bits| WIRE[bits]).collect();
    Some(Line::styled(row.trim_end().to_owned(), Color::DarkGray))
}
fn connect(width: usize, edges: &[(usize, usize)]) -> Option<Vec<Line<'static>>> {
    for merge in [false, true] {
        if let Some(row) = track(width, edges, merge, []) {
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
    if let Some(top) = track(width, &fork, false, [])
        && let Some(bottom) = track(width, &join, true, [])
    {
        return Some(vec![top, bottom]);
    }
    stacked_tracks(width, edges)
}

// When forks interleave, give each parent its own row. Keep one distinct
// column per incoming edge until the final row joins it to the right child.
fn stacked_tracks(width: usize, edges: &[(usize, usize)]) -> Option<Vec<Line<'static>>> {
    let mut parents = BTreeMap::new();
    for &(a, b) in edges {
        parents.entry(b).or_insert_with(Vec::new).push(a);
    }
    let mut forks = BTreeMap::new();
    let mut join = Vec::new();
    for (b, mut from) in parents {
        from.sort_unstable();
        let start = b.checked_sub(from.len() - 1)?;
        for (j, a) in from.into_iter().enumerate() {
            let via = start + 2 * j;
            if via >= width {
                return None;
            }
            forks.entry(a).or_insert_with(Vec::new).push((a, via));
            join.push((via, b));
        }
    }
    let bottom = track(width, &join, true, [])?;
    let mut live: HashSet<_> = forks.keys().copied().collect();
    // Existing vertical lanes stay live but need no row of their own.
    forks.retain(|&a, branches| branches.len() > 1 || branches[0].1 != a);
    let mut forks: Vec<_> = forks.into_iter().collect();
    // Route toward the leftmost destinations first so those wires can
    // clear the way for forks reaching across the diagram.
    forks.sort_by_key(|(_, branches)| branches[0].1);
    let mut rows = Vec::new();
    for (a, branches) in forks {
        live.remove(&a);
        rows.push(track(width, &branches, false, live.iter().copied())?);
        live.extend(branches.iter().map(|&(_, via)| via));
    }
    rows.push(bottom);
    Some(rows)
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
            map.paths.push((p, i));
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
            // Keep one blank cell on the left even when rounding mixed
            // odd/even label widths into tightly packed slots.
            x.insert(id, left + (slot / 2).max(sizes[j] / 2 + 1));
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

impl<'a> Node<'a> {
    pub fn new(name: &'a str, score: String, icon: &str, color: Color, selected: bool) -> Self {
        let (cursor, style) = if selected {
            ("›", Style::new().bold().black().on_cyan())
        } else {
            (" ", Style::new().fg(color))
        };
        Self {
            name,
            score,
            marker: format!("{cursor} {icon}"),
            style,
            parents: vec![],
        }
    }
}

// Nodes are in topological order. If the graph won't fit, keep the selected
// node's neighborhood visible and list the rest below it.
pub fn draw(
    nodes: &mut [Node],
    edges: &[(&str, &str)],
    selected: usize,
    width: u16,
    labels: [&str; 3],
) -> Map {
    let index: HashMap<_, _> = nodes.iter().enumerate().map(|(i, n)| (n.name, i)).collect();
    let mut complete = true;
    for &(a, b) in edges {
        if let (Some(&p), Some(&q)) = (index.get(a), index.get(b)) {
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
            .find_map(|compact| diagram(nodes, ids, focus, width as usize, compact))
    };
    let all: Vec<_> = (0..nodes.len()).collect();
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
    if local.len() > 1
        && let Some(small) = render(&local, Some(selected))
    {
        map = small;
    } else {
        map.group(labels[0], nodes, parents, width);
        map.group("Selected", nodes, &[selected], width);
        map.group(labels[1], nodes, &children, width);
    }
    let others: Vec<_> = all.into_iter().filter(|i| !local.contains(i)).collect();
    map.group(labels[2], nodes, &others, width);
    map.focused = true;
    map
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn crossings_are_not_prerequisite_junctions() {
        let lines = connect(17, &[(2, 4), (2, 12), (8, 4), (14, 12)]).unwrap();
        assert_eq!(
            lines.iter().map(ToString::to_string).collect::<Vec<_>>(),
            [
                "  └┬────╳──┐  │",
                "   │ ┌──┘  │  │",
                "   │ │     │ ┌┘",
                "   └┬┘     └┬┘",
            ]
        );
        assert!(track(17, &[(2, 3), (2, 11)], false, [3]).is_none());
        let with_lane = connect(17, &[(0, 0), (2, 4), (2, 12), (8, 4), (14, 12)]).unwrap();
        assert_eq!(with_lane.len(), lines.len());
        assert!(with_lane.iter().all(|row| row.to_string().starts_with('│')));
    }
}
