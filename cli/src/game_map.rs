//! One game picker for the launcher and the dock. Loading the map must not open a
//! workspace, start Lean, create files, or change any game's trusted endpoint.
use crate::{api::Api, clean, prose, workspace::Workspace};
use anyhow::{Context, Result, ensure};
use crossterm::event::{
    Event, KeyCode as Key, KeyEventKind, KeyModifiers, MouseButton, MouseEventKind as Mouse,
};
use lean4game_core::game_id;
use ratatui::{
    prelude::*,
    widgets::{Block, Borders, Paragraph},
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
    fn score(&self) -> String {
        if self.issue.is_some() {
            return "! Check workspace".into();
        }
        if self.total == 0 {
            return "".into();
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
    columns: usize,
    top: usize,
    hits: Vec<(Rect, usize)>,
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
        let selected = games
            .iter()
            .position(|g| Some(&g.id) == last.as_ref())
            .unwrap_or(0);
        Ok(Self {
            games,
            current: current.map(str::to_owned),
            selected,
            columns: 1,
            top: 0,
            hits: vec![],
            buttons: vec![],
            filter: String::new(),
            search: false,
            error: String::new(),
        })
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
    pub fn draw(&mut self, f: &mut Frame) {
        let area = f.area();
        self.hits.clear();
        self.buttons.clear();
        if area.width < 12 || area.height < 5 {
            f.render_widget("Resize…", area);
            return;
        }
        let ids = self.indices();
        let [header, grid, info, footer] = Layout::vertical([
            Constraint::Length(1),
            Constraint::Min(1),
            Constraint::Length(1),
            Constraint::Length(1),
        ])
        .areas(area);
        let count = ids.len();
        self.selected = self.selected.min(count.saturating_sub(1));
        let current = ids.get(self.selected).map(|&i| &self.games[i]);
        let title = format!(
            "GAME MAP  ·  {} / {}",
            (self.selected + 1).min(count),
            count
        );
        f.render_widget(Line::raw(title).bold().cyan(), header);
        let compact = grid.height < 5 || grid.width < 25;
        let height = if compact { 1 } else { 4 };
        let rows = (grid.height / height) as usize;
        self.columns = (grid.width as usize / 28).clamp(1, 4).min(count.max(1));
        let row = self.selected / self.columns;
        self.top = self
            .top
            .min(row)
            .min(count.div_ceil(self.columns).saturating_sub(rows))
            .max((row + 1).saturating_sub(rows));
        let width = grid.width / self.columns as u16;
        for (i, &index) in ids
            .iter()
            .enumerate()
            .skip(self.top * self.columns)
            .take(rows * self.columns)
        {
            let game = &self.games[index];
            let cell = Rect::new(
                grid.x + (i % self.columns) as u16 * width,
                grid.y + (i / self.columns - self.top) as u16 * height,
                width,
                height,
            );
            self.hits.push((cell, i));
            let active = self.current.as_ref() == Some(&game.id);
            let done = game.total > 0 && game.total == game.done;
            let (mark, color) = if game.issue.is_some() {
                ("!", Color::LightRed)
            } else if active {
                ("◉", Color::Cyan)
            } else if done {
                ("✓", Color::Green)
            } else if game.done > 0 {
                ("◐", Color::Yellow)
            } else {
                ("◇", Color::LightBlue)
            };
            let selected = i == self.selected;
            let style = Style::new().fg(color).bold();
            let heading = format!("{} {mark} {} ", if selected { "›" } else { " " }, game.id);
            let id = Line::styled(heading, if selected { style.reversed() } else { style });
            if compact {
                f.render_widget(id, cell);
            } else {
                let frame = Block::new()
                    .borders(Borders::ALL)
                    .border_type(ratatui::widgets::BorderType::Rounded)
                    .border_style(if selected {
                        style
                    } else {
                        Style::new().dark_gray()
                    })
                    .title(id);
                f.render_widget(
                    Paragraph::new(vec![
                        Line::raw(game.title.as_str()),
                        Line::raw(game.score()).gray(),
                    ])
                    .block(frame),
                    cell,
                );
            }
        }
        if let Some(game) = current {
            let detail = if let Some(issue) = &game.issue {
                issue.clone()
            } else if compact {
                format!("{}  {}", game.id, game.score())
            } else if Line::raw(&game.title).width() > width.saturating_sub(2) as usize {
                game.title.clone()
            } else if self.current.as_ref() == Some(&game.id) {
                "Current game · Enter for worlds".to_string()
            } else if game.done > 0 {
                format!("{} · {} levels complete", game.id, game.score())
            } else {
                String::new()
            };
            f.render_widget(Line::raw(detail).cyan(), info);
        } else {
            f.render_widget("No matching games", grid);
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
                    if let Some((_, i)) = self
                        .hits
                        .iter()
                        .find(|(rect, _)| rect.contains(Position::new(e.column, e.row)))
                    {
                        self.selected = *i;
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
        let end = ids.len().saturating_sub(1);
        match cmd {
            "search" => self.search = true,
            "back" if self.search || !self.filter.is_empty() => {
                self.search = false;
                self.filter.clear();
                self.selected = ids.get(self.selected).copied().unwrap_or(0);
            }
            "back" | "quit" => return Choice::Cancel,
            "left" => self.selected = self.selected.saturating_sub(1),
            "right" => self.selected = (self.selected + 1).min(end),
            "up" => self.selected = self.selected.saturating_sub(self.columns),
            "down" => self.selected = (self.selected + self.columns).min(end),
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
        GameMap {
            games: (0..14)
                .map(|n| Game {
                    id: format!("game-{n}"),
                    title: format!("Game {n}"),
                    total: 10,
                    worlds: 2,
                    done: n % 11,
                    issue: None,
                })
                .collect(),
            selected: 0,
            top: 0,
            columns: 1,
            current: Some("game-3".into()),
            hits: vec![],
            buttons: vec![],
            filter: String::new(),
            search: false,
            error: String::new(),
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
                let cell = map.hits.iter().find(|(_, index)| *index == i).unwrap().0;
                assert!(cell.bottom() <= h - 2 && cell.right() <= w);
                map.selected = 0;
                let command = map.input(Event::Mouse(MouseEvent {
                    kind: Mouse::Down(MouseButton::Left),
                    column: cell.x + 2,
                    row: cell.y,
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
