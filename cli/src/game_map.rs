//! One game picker for the launcher and the dock. Loading the map must not open a
//! workspace, start Lean, create files, or change any game's trusted endpoint.
use crate::{
    api::Api,
    clean,
    graph::{self, Map, Node},
    prose,
    workspace::Workspace,
};
use anyhow::{Context, Result, ensure};
use crossterm::event::{
    Event, KeyCode as Key, KeyEventKind, KeyModifiers, MouseButton, MouseEventKind as Mouse,
};
use lean4game_core::game_id;
use ratatui::{
    prelude::*,
    widgets::{Paragraph, Wrap},
};
use serde::Deserialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    sync::Arc,
    time::Duration,
};
use tokio::{task::JoinSet, time::timeout};

#[derive(Deserialize)]
struct Summary {
    #[serde(default)]
    title: String,
    #[serde(rename = "worldSize")]
    sizes: BTreeMap<String, u32>,
}
struct Game {
    id: String,
    title: String,
    worlds: usize,
    total: usize,
    done: usize,
    issue: Option<String>,
}
impl Game {
    fn load(
        id: String,
        library: &Path,
        trust: &Path,
        server: &str,
        summary: Option<Summary>,
    ) -> Self {
        let mut game = Self {
            id,
            title: String::new(),
            worlds: 0,
            total: 0,
            done: 0,
            issue: None,
        };
        if let Some(data) = &summary {
            game.title = prose::title(&data.title);
            game.worlds = data.sizes.values().filter(|&&n| n > 0).count();
            game.total = data.sizes.values().map(|&n| n as usize).sum();
        }
        let result = Workspace::lookup(library, trust, server, &game.id).and_then(|ws| {
            if let Some(ws) = ws {
                let progress = ws.progress()?;
                if summary.is_none() {
                    game.total = ws.manifest.files.len();
                    game.worlds = ws.manifest.files.iter().filter(|f| f.level == 1).count();
                }
                game.done =
                    ws.manifest
                        .files
                        .iter()
                        .filter(|f| {
                            summary.as_ref().is_none_or(|s| {
                                s.sizes.get(&f.world).is_some_and(|&n| n >= f.level)
                            }) && progress.done(f)
                        })
                        .count();
            }
            Ok(())
        });
        game.issue = result.err().map(|e| clean(&e.to_string()));
        game
    }
    fn node(&self, current: Option<&str>, selected: bool) -> Node<'_> {
        let (mark, color) = if self.issue.is_some() {
            ("!", Color::LightRed)
        } else if current == Some(&self.id) {
            ("◉", Color::Cyan)
        } else if self.total > 0 && self.done == self.total {
            ("✓", Color::Green)
        } else if self.done > 0 {
            ("◐", Color::Yellow)
        } else {
            ("◇", Color::LightBlue)
        };
        let progress = if self.total == 0 || self.issue.is_some() {
            "—".into()
        } else {
            format!("{}/{}", self.done, self.total)
        };
        Node::new(&self.id, progress, mark, color, selected)
    }
    fn score(&self) -> String {
        if self.total == 0 {
            return "Progress unavailable".into();
        }
        let noun = if self.worlds == 1 { "world" } else { "worlds" };
        format!("{} {noun} · {}/{}", self.worlds, self.done, self.total)
    }
}

#[derive(Debug, PartialEq)]
pub enum Choice {
    Browse,
    Cancel,
    Open(String),
}
pub struct GameMap {
    games: Vec<Game>,
    current: Option<String>,
    selected: usize,
    paths: Vec<(&'static str, &'static str)>,
    connected: usize,
    map: Map,
    body: Rect,
    top: u16,
    buttons: Vec<(Rect, &'static str)>,
    filter: String,
    search: bool,
    pub error: String,
}
impl GameMap {
    pub async fn load(
        library: &Path,
        trust: &Path,
        server: &str,
        current: Option<&str>,
    ) -> Result<Self> {
        let api = Arc::new(Api::new(server)?);
        let names = timeout(Duration::from_secs(5), api.games())
            .await
            .context("Game list timed out")??;
        let mut ids = BTreeSet::new();
        for name in &names {
            ids.insert(game_id(name)?.to_owned());
        }
        if let Some(id) = current {
            ids.insert(id.to_owned());
        }
        ensure!(!ids.is_empty(), "No games listed on this server");
        // Metadata is optional. Bound parallelism and the whole batch, even when
        // a server lists hundreds of games or a single endpoint is offline.
        let mut jobs = JoinSet::new();
        let mut remaining = ids.iter();
        let mut summaries = BTreeMap::new();
        let _ = timeout(Duration::from_secs(2), async {
            loop {
                while jobs.len() < 4 {
                    let Some(id) = remaining.next().cloned() else {
                        break;
                    };
                    let api = api.clone();
                    jobs.spawn(async move {
                        let data = api.get::<Summary>(&["data", &id, "game"]).await.ok();
                        (id, data)
                    });
                }
                match jobs.join_next().await {
                    Some(Ok((id, Some(data)))) => {
                        summaries.insert(id, data);
                    }
                    Some(_) => (),
                    None => break,
                }
            }
        })
        .await;
        let games: Vec<_> = ids
            .into_iter()
            .map(|id| {
                let data = summaries.remove(&id);
                Game::load(id, library, trust, server, data)
            })
            .collect();
        let last = current
            .map(str::to_owned)
            .or_else(|| Workspace::last_game(library, trust));
        Ok(Self::new(games, current, last.as_deref()))
    }
    fn new(mut games: Vec<Game>, current: Option<&str>, last: Option<&str>) -> Self {
        // Paths are suggestions between installed games, never unlock conditions.
        // Keep unconnected or server-specific games after the routed part so a
        // growing catalog cannot force the entire diagram into focus mode.
        let mut paths: Vec<(&str, &str)> =
            serde_json::from_str(include_str!("../../catalog/paths.json"))
                .expect("bundled game paths");
        let installed: BTreeSet<_> = games.iter().map(|g| g.id.as_str()).collect();
        paths.retain(|(a, b)| installed.contains(a) && installed.contains(b));
        let linked: BTreeSet<_> = paths.iter().flat_map(|&(a, b)| [a, b]).collect();
        let order = graph::order(linked.into_iter().collect(), &paths);
        let rank: BTreeMap<_, _> = order.iter().enumerate().map(|(i, &id)| (id, i)).collect();
        games.sort_by_key(|g| rank.get(g.id.as_str()).copied().unwrap_or(order.len()));
        let selected = games
            .iter()
            .position(|g| Some(g.id.as_str()) == last)
            .unwrap_or(0);
        Self {
            games,
            current: current.map(str::to_owned),
            selected,
            paths,
            connected: order.len(),
            map: Map::default(),
            body: Rect::default(),
            top: 0,
            buttons: vec![],
            filter: String::new(),
            search: false,
            error: String::new(),
        }
    }
    fn indices(&self) -> Vec<usize> {
        let query = self.filter.to_lowercase();
        self.games
            .iter()
            .enumerate()
            .filter(|(_, g)| g.id.contains(&query) || g.title.to_lowercase().contains(&query))
            .map(|(i, _)| i)
            .collect()
    }
    fn layout(&self, ids: &[usize], width: u16) -> Map {
        let mut nodes: Vec<_> = ids
            .iter()
            .enumerate()
            .map(|(i, &index)| self.games[index].node(self.current.as_deref(), i == self.selected))
            .collect();
        // A search result list must not imply links across omitted games.
        let linked = if self.search { 0 } else { self.connected };
        let mut map = if linked > 0 {
            graph::draw(
                &mut nodes[..linked],
                &self.paths,
                self.selected,
                width,
                ["↑ Earlier", "↓ Try next", "Other games"],
            )
        } else {
            Map::default()
        };
        // A standalone game has no neighborhood to focus on. If the full
        // graph is too wide, show the list rather than focusing another game.
        let start = if map.lines.is_empty() { 0 } else { linked };
        if start < nodes.len() {
            let heading = if start > 0 { "More games" } else { "" };
            map.group(
                heading,
                &nodes,
                &(start..nodes.len()).collect::<Vec<_>>(),
                width,
            );
        }
        map
    }
    pub fn draw(&mut self, f: &mut Frame) {
        let area = f.area();
        self.buttons.clear();
        if area.width < 12 || area.height < 5 {
            self.body = Rect::default();
            f.render_widget("Resize…", area);
            return;
        }
        let ids = self.indices();
        let tall = area.height >= 10;
        let [header, body, info, footer] = Layout::vertical([
            Constraint::Length(1),
            Constraint::Min(1),
            Constraint::Length(if tall { 2 } else { 1 }),
            Constraint::Length(1),
        ])
        .areas(area);
        let count = ids.len();
        self.selected = self.selected.min(count.saturating_sub(1));
        // Limit wire length on wide monitors. Mouse coordinates refer to this
        // very same viewport, including after resize, filtering and scrolling.
        let width = body.width.min(90);
        self.body = Rect::new(
            body.x + (body.width - width) / 2,
            body.y,
            width,
            body.height,
        );
        self.map = self.layout(&ids, width);
        let subtitle = if self.search {
            format!("{count} matches")
        } else if self.map.focused {
            "Focus".into()
        } else if self.connected > 0 {
            "Suggested paths".into()
        } else {
            format!("{count} games")
        };
        let mut title = format!("GAME MAP  ·  {subtitle}");
        if Line::raw(&title).width() > header.width as usize {
            title = "GAME MAP".into();
        }
        f.render_widget(Line::raw(title).bold().cyan(), header);
        if let Some(&i) = ids.get(self.selected) {
            let target = self.map.bounds(self.selected);
            let height = self.body.height;
            self.top = self.top.min(target.y).max(
                target
                    .y
                    .saturating_add(target.height.min(height))
                    .saturating_sub(height),
            );
            let mut lines = std::mem::take(&mut self.map.lines);
            if !self.search
                && self.connected > 0
                && lines.len() + 2 <= height as usize
                && width >= 39
            {
                lines.push(Line::default());
                lines.push(
                    Line::raw("✓ Done   ◉ Active   ◐ Started   ◇ Open")
                        .dark_gray()
                        .centered(),
                );
            }
            let text = Paragraph::new(lines).wrap(Wrap { trim: false });
            let row_count = text.line_count(width).min(u16::MAX as usize) as u16;
            self.top = self.top.min(row_count.saturating_sub(height));
            f.render_widget(text.scroll((self.top, 0)), self.body);
            let game = &self.games[i];
            let name = if game.title.is_empty() || game.title == "[Game] Title" {
                &game.id
            } else {
                &game.title
            };
            let mut details = vec![];
            if tall {
                details.push(Line::raw(name.as_str()).bold().cyan());
            }
            if let Some(issue) = &game.issue {
                details.push(Line::raw(issue.as_str()).light_red());
            } else {
                details.push(Line::raw(game.score()).gray());
            }
            f.render_widget(Paragraph::new(details), info);
        } else {
            f.render_widget("No matching games", self.body);
        }
        let line = if !self.error.is_empty() {
            Line::raw(clean(&self.error)).light_red()
        } else if self.search || !self.filter.is_empty() {
            Line::raw(format!("/ {}▏", self.filter)).yellow()
        } else {
            let labels = if area.width >= 48 {
                ["[Enter] Open", "[/] Find", "[Esc] Back"]
            } else if area.width >= 29 {
                ["↵ Open", "/ Find", "Esc Back"]
            } else {
                ["Open", "Find", "Back"]
            };
            let mut line = Line::default();
            for (label, command) in labels.into_iter().zip(["select", "search", "back"]) {
                let x = line.width() as u16;
                let text = Span::raw(label);
                self.buttons
                    .push((Rect::new(x, footer.y, text.width() as u16, 1), command));
                line.push_span(text);
                line.push_span(if area.width >= 29 { "   " } else { " " });
            }
            if area.width >= 52 {
                line.push_span("←↑↓→ Move");
            }
            line.gray()
        };
        f.render_widget(line, footer);
    }
    pub fn input(&mut self, event: Event) -> &'static str {
        match event {
            Event::Key(k) if k.kind != KeyEventKind::Release => {
                if k.modifiers.contains(KeyModifiers::CONTROL)
                    && matches!(k.code, Key::Char('c' | 'd'))
                {
                    return "quit";
                }
                if self.search {
                    match k.code {
                        Key::Esc => return "back",
                        Key::Enter => return "select",
                        Key::Backspace => {
                            self.filter.pop();
                        }
                        Key::Char(c) if !c.is_control() => self.filter.push(c),
                        Key::Up => return "up",
                        Key::Down => return "down",
                        _ => return "",
                    }
                    self.selected = 0;
                    self.error.clear();
                    return "";
                }
                match k.code {
                    Key::Char('/') => "search",
                    Key::Char('q') => "quit",
                    Key::Esc => "back",
                    Key::Enter => "select",
                    Key::Left | Key::Char('h') => "left",
                    Key::Right | Key::Char('l') => "right",
                    Key::Up | Key::Char('k') => "up",
                    Key::Down | Key::Char('j') => "down",
                    _ => "",
                }
            }
            Event::Mouse(e) => match e.kind {
                Mouse::ScrollDown => "down",
                Mouse::ScrollUp => "up",
                Mouse::Down(MouseButton::Left) => {
                    if self.body.contains(Position::new(e.column, e.row))
                        && let Some(i) = self.map.hit(
                            e.column - self.body.x,
                            (e.row - self.body.y).saturating_add(self.top),
                        )
                    {
                        self.selected = i;
                        "select"
                    } else {
                        self.buttons
                            .iter()
                            .find(|(rect, _)| rect.contains(Position::new(e.column, e.row)))
                            .map_or("", |(_, cmd)| *cmd)
                    }
                }
                _ => "",
            },
            _ => "",
        }
    }
    pub fn action(&mut self, cmd: &str) -> Choice {
        if cmd.is_empty() {
            return Choice::Browse;
        }
        self.error.clear();
        let ids = self.indices();
        match cmd {
            "search" => self.search = true,
            "back" if self.search || !self.filter.is_empty() => {
                self.search = false;
                self.filter.clear();
                self.selected = ids.get(self.selected).copied().unwrap_or(0);
            }
            "back" | "quit" => return Choice::Cancel,
            "left" | "right" | "up" | "down" => {
                self.selected = self.map.step(self.selected, cmd);
            }
            "select" => {
                let Some(&index) = ids.get(self.selected) else {
                    return Choice::Browse;
                };
                let game = &self.games[index];
                if let Some(issue) = &game.issue {
                    self.error = issue.clone();
                } else {
                    return Choice::Open(game.id.clone());
                }
            }
            _ => (),
        }
        Choice::Browse
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crossterm::event::{KeyEvent, MouseEvent};
    use ratatui::backend::TestBackend;
    fn fixture() -> GameMap {
        GameMap::new(
            (0..14)
                .map(|n| Game {
                    id: format!("game-{n}"),
                    title: format!("Game {n}"),
                    total: 10,
                    worlds: 2,
                    done: n % 11,
                    issue: None,
                })
                .collect(),
            Some("game-3"),
            None,
        )
    }
    fn bundled() -> Vec<Game> {
        [
            ("analysis", 139),
            ("geometry", 36),
            ("knights", 59),
            ("linalg", 43),
            ("logic", 88),
            ("nng4", 79),
            ("number-theory", 64),
            ("proofs", 158),
            ("proofs-verbose", 158),
            ("quantum", 74),
            ("robo", 156),
            ("stg4", 51),
            ("vector", 96),
            ("verify", 48),
        ]
        .into_iter()
        .map(|(id, total)| Game {
            id: id.to_owned(),
            title: id.to_uppercase(),
            worlds: 1,
            total,
            done: total,
            issue: None,
        })
        .collect()
    }
    #[test]
    fn all_routes_fit_a_split_even_with_full_scores() {
        let map = GameMap::new(bundled(), None, None);
        assert_eq!(map.games[map.selected].id, "nng4");
        let ids = map.indices();
        let id = |name| map.games.iter().position(|g| g.id == name).unwrap();
        for width in 36..=100 {
            let drawing = map.layout(&ids, width);
            assert!(!drawing.focused, "width {width}");
            assert_eq!(drawing.hits().len(), ids.len());
            assert!(
                drawing
                    .lines
                    .iter()
                    .all(|line| line.width() <= width as usize)
            );
            for &(i, rect) in drawing.hits() {
                let name = drawing.lines[rect.y as usize].to_string();
                assert!(name.contains(&map.games[i].id));
                for y in rect.y..rect.bottom() {
                    assert_eq!(drawing.hit(rect.x + rect.width / 2, y), Some(i));
                }
            }
            let row = |name| drawing.bounds(id(name)).y;
            for &(from, to) in &map.paths {
                assert!(row(from) < row(to));
            }
            assert!(
                drawing
                    .lines
                    .iter()
                    .any(|line| line.to_string().contains('─'))
            );
            assert_eq!(drawing.step(id("logic"), "right"), id("proofs"));
            assert_eq!(drawing.step(id("logic"), "down"), id("knights"));
            assert_eq!(drawing.step(id("proofs-verbose"), "up"), id("proofs"));
        }
    }
    #[test]
    fn disconnected_games_do_not_hide_the_graph_or_invent_paths() {
        let mut games = bundled();
        games.retain(|g| ["logic", "knights", "linalg", "analysis"].contains(&g.id.as_str()));
        games.extend(fixture().games);
        let map = GameMap::new(games, None, Some("game-12"));
        assert_eq!(map.paths, [("logic", "knights")]);
        assert_eq!(map.games[map.selected].id, "game-12");
        let drawing = map.layout(&map.indices(), 40);
        assert!(!drawing.focused);
        assert!(
            drawing
                .lines
                .iter()
                .any(|line| line.to_string() == "More games")
        );
        assert_eq!(drawing.hits().len(), map.games.len());
        assert_eq!(drawing.step(1, "down"), 2);

        let mut games = bundled();
        games.extend(fixture().games);
        let map = GameMap::new(games, None, Some("game-12"));
        let narrow = map.layout(&map.indices(), 16);
        assert_eq!(narrow.hits().len(), map.games.len());
        assert!(
            !narrow
                .lines
                .iter()
                .any(|line| line.to_string() == "Selected")
        );
        assert!(
            narrow
                .lines
                .iter()
                .any(|line| line.to_string().contains("› ◐ game-12"))
        );
    }
    #[test]
    fn scrolling_and_search_preserve_game_identity() {
        let mut map = GameMap::new(bundled(), Some("logic"), Some("logic"));
        for (w, h) in [(36, 10), (76, 26), (142, 42), (21, 12)] {
            let mut term = Terminal::new(TestBackend::new(w, h)).unwrap();
            for i in 0..map.games.len() {
                map.selected = i;
                term.draw(|f| map.draw(f)).unwrap();
                let target = map.map.bounds(i);
                let row = map.body.y + target.bottom() - 1 - map.top;
                let column = map.body.x + target.x + target.width / 2;
                assert!(map.body.contains(Position::new(column, row)));
                map.selected = 0;
                let cmd = map.input(Event::Mouse(MouseEvent {
                    kind: Mouse::Down(MouseButton::Left),
                    column,
                    row,
                    modifiers: KeyModifiers::NONE,
                }));
                assert_eq!(map.action(cmd), Choice::Open(map.games[i].id.clone()));
            }
            map.action("search");
            map.filter = "linalg".into();
            term.draw(|f| map.draw(f)).unwrap();
            assert_eq!(map.action("select"), Choice::Open("linalg".into()));
            map.action("back");
            assert_eq!(map.games[map.selected].id, "linalg");
        }
    }
    #[test]
    fn scroll_resize_search_and_mouse() {
        let mut map = fixture();
        for (w, h) in [(18, 6), (37, 12), (85, 20), (132, 31)] {
            let mut term = Terminal::new(TestBackend::new(w, h)).unwrap();
            for i in 0..14 {
                map.selected = i;
                term.draw(|f| map.draw(f)).unwrap();
                let cell = map.map.bounds(i);
                assert!(
                    cell.y >= map.top
                        && cell.y - map.top < map.body.height
                        && cell.right() <= map.body.width
                );
                map.selected = 0;
                let command = map.input(Event::Mouse(MouseEvent {
                    kind: Mouse::Down(MouseButton::Left),
                    column: map.body.x + cell.x + 2,
                    row: map.body.y + (cell.y - map.top),
                    modifiers: KeyModifiers::NONE,
                }));
                assert_eq!(map.action(command), Choice::Open(format!("game-{i}")));
            }
        }
        for (rect, action) in map.buttons.clone() {
            let command = map.input(Event::Mouse(MouseEvent {
                kind: Mouse::Down(MouseButton::Left),
                column: rect.x + 1,
                row: rect.y,
                modifiers: KeyModifiers::NONE,
            }));
            assert_eq!(command, action);
        }
        for c in "/Game 12".chars() {
            let cmd = map.input(Event::Key(KeyEvent::new(Key::Char(c), KeyModifiers::NONE)));
            map.action(cmd);
        }
        assert_eq!(map.action("select"), Choice::Open("game-12".into()));
        assert_eq!(map.action("back"), Choice::Browse);
        assert_eq!(map.selected, 12);
        map.games[12].issue = Some("Unsafe".into());
        assert_eq!(map.action("select"), Choice::Browse);
        assert_eq!(map.error, "Unsafe");
        assert_eq!(map.action("back"), Choice::Cancel);
    }
}
