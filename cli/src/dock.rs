//! The terminal owns only presentation state. Proofs, navigation and progress come from the coordinator.
use crate::{
    clean,
    coordinator::Client,
    game_map::{Choice, GameMap},
    goals::Inspector,
    graph::Map,
    inventory_search::Search,
    inventory_view,
    player::Checked,
    prose::{self, title},
    terminal::{inventory, neighbor},
    workspace::{Level, Workspace},
    world_map,
};
use anyhow::{Context, Result};
use crossterm::{
    event::{
        self, DisableMouseCapture, EnableMouseCapture, Event, KeyCode as Key, KeyEventKind,
        KeyModifiers, MouseButton, MouseEventKind as Mouse,
    },
    execute,
};
use ratatui::{
    prelude::*,
    widgets::{Paragraph, Wrap},
};
use serde_json::{Value, json};
use std::{io::stdout, path::Path, time::Duration};
use tokio::{sync::mpsc, time::Instant};

const CHECK_NOTICE_DELAY: Duration = Duration::from_millis(300);

const HELP: &str = "1 Goals   2 Inventory   3 Map\n4       Jump to the level guide in Goals\ng       Game map\nTab     Cycle tabs\n↑ ↓     Scroll or select\n← →     Move across map branches\nEnter   Open selection\n/       Search names, statements and docs\nh       Reveal a hint in Goals\n[ ]     Previous / next tactic\nP       Pin / clear goal snapshot\no       Toggle proof outline\nn p     Next / previous level\nr       Retry Lean\nEsc     Back\nq       Quit";
#[derive(Default, PartialEq, Clone, Copy)]
enum Tab {
    #[default]
    Goals,
    Inventory,
    Map,
}
#[derive(Default)]
struct Dock {
    checked: Option<Checked>,
    version: Option<i64>,
    inspector: Inspector,
    // The guide belongs to the checked step, not the cursor. Reuse the
    // rendered Markdown and math while inspecting tactics or scrolling.
    guide: Option<Guide>,
    jump: Option<Jump>,
    check_notice_at: Option<Instant>,
    failure: Option<String>,
    tab: Tab,
    help: bool,
    search: bool,
    filter: String,
    index: Search,
    detail: Option<Vec<Line<'static>>>,
    world: Option<String>,
    map: Option<Map>,
    active_path: String,
    body: Rect,
    footer_hits: Vec<(Rect, &'static str)>,
    breadcrumb: Option<(Rect, &'static str)>,
    selected: usize,
    scroll: usize,
    error: String,
    // Row hit targets are calculated by the same pass that lays out wrapped text.
    hits: Vec<Option<usize>>,
    tabs: Vec<(u16, Tab)>,
}
fn divider(width: u16) -> Line<'static> {
    Line::styled("┄".repeat(width as usize), Color::DarkGray)
}
fn lines(out: &mut Vec<Line<'static>>, s: &str, color: Color) {
    out.extend(clean(s).lines().map(|s| Line::styled(s.to_owned(), color)));
}
enum Jump {
    Guide,
    Hint,
}
#[derive(Default)]
struct Guide {
    lines: Vec<Line<'static>>,
    last_revealed: usize,
}
fn guide(c: &Checked) -> Guide {
    let mut out = Guide::default();
    let mut sections = vec![];
    if let Some(s) = c.data["introduction"].as_str() {
        sections.push((s, false));
    }
    sections.extend(c.hints().0.into_iter().map(|h| (h.text.as_str(), h.hidden)));
    if c.result.solved() && !c.unsaved {
        if let Some(s) = c.data["conclusion"].as_str() {
            sections.push((s, false));
        }
        let earned = inventory(c, false)
            .into_iter()
            .filter(|(k, t)| {
                t["new"] == true || (*k == "theorem" && t["name"] == c.data["statementName"])
            })
            .map(|(_, tile)| inventory_view::display_name(tile))
            .collect::<Vec<_>>();
        if !earned.is_empty() {
            lines(&mut out.lines, "UNLOCKED", Color::Cyan);
            lines(&mut out.lines, &earned.join(" · "), Color::Green)
        }
    }
    let mut started = false;
    for (source, revealed) in sections {
        let text = prose::render(source);
        if text.is_empty() {
            continue;
        }
        if !out.lines.is_empty() {
            out.lines.push(Line::default());
        }
        if !started {
            out.lines.push(Line::styled("LEVEL GUIDE", Color::Magenta));
            started = true;
        }
        // Public hints can follow a hidden one, including on another goal.
        if revealed {
            out.last_revealed = out.lines.len();
        }
        out.lines.extend(text);
    }
    out
}
impl Dock {
    fn switch(&mut self, tab: Tab) {
        self.tab = tab;
        self.jump = None;
        self.search = false;
        self.help = false;
        self.detail = None;
        self.world = None;
        self.scroll = 0;
        self.selected = 0;
    }
    fn listing(&self) -> bool {
        !self.help && matches!(self.tab, Tab::Map | Tab::Inventory) && self.detail.is_none()
    }
    fn active_level<'a>(&'a self, ws: &'a Workspace) -> Option<&'a Level> {
        self.checked.as_ref().map(|c| &c.file).or_else(|| {
            ws.manifest
                .files
                .iter()
                .find(|f| f.path == self.active_path)
        })
    }
    fn open_map(&mut self, ws: &Workspace) {
        self.switch(Tab::Map);
        let worlds = world_map::order(&ws.manifest);
        let file = self.active_level(ws);
        if worlds.len() == 1 {
            self.selected = file.map_or(0, |f| f.level.saturating_sub(1) as usize);
            self.world = Some(worlds[0].into());
        } else if let Some(f) = file {
            self.selected = worlds.iter().position(|&w| w == f.world).unwrap_or(0);
        }
    }
    fn draw(&mut self, f: &mut Frame, ws: &Workspace, now: Instant) {
        let area = f.area();
        self.hits.clear();
        self.map = None;
        self.tabs.clear();
        self.footer_hits.clear();
        self.breadcrumb = None;
        if area.height < 5 || area.width < 12 {
            f.render_widget(Paragraph::new("Resize…"), area);
            return;
        }
        let wrap = Wrap { trim: false };
        let mut context = Vec::new();

        // Use the real title in its final position while Lean prepares the first goals.
        let checking = self.check_notice_at.is_some();
        let slow = self.check_notice_at.is_some_and(|at| now >= at);
        if let Some(file) = self.active_level(ws) {
            let mut heading = format!("{} / {:02}", file.world.to_uppercase(), file.level);
            if let Some(name) = self
                .checked
                .as_ref()
                .and_then(|c| c.data["title"].as_str())
                .filter(|name| !name.is_empty())
                .or(file.title.as_deref())
            {
                heading.push_str(&format!(" · {}", title(name)));
            }
            context.push(Line::styled(clean(&heading), Style::new().cyan().bold()));
        }
        if let Some(c) = &self.checked {
            // Don't flash a new row on every edit, or present an old solution as current.
            if checking && (c.result.solved() || c.result.completed_with_warnings) {
                context.push(Line::styled("Previous result", Color::DarkGray));
            } else if c.unsaved {
                context.push(Line::styled(
                    if c.result.solved() {
                        "Solved · save to finish"
                    } else {
                        "Unsaved preview"
                    },
                    Color::Yellow,
                ));
            } else if c.result.solved() {
                context.push(Line::styled("✓ Completed", Color::Green));
            } else if c.result.completed_with_warnings {
                context.push(Line::styled("Warnings · not completed", Color::Yellow));
            }
            if self.tab == Tab::Inventory
                && !self.help
                && let Some(g) = self.inspector.active(c).first()
            {
                context.push(Line::styled(clean(&format!("⊢ {}", g.ty)), Color::Yellow));
            }
        }
        let proof_height = Paragraph::new(context.clone())
            .wrap(wrap)
            .line_count(area.width)
            .min(area.height.saturating_sub(8).max(1) as usize) as u16;
        let separator = u16::from(proof_height > 0 && area.height >= 12);
        let title_height = u16::from(matches!(self.tab, Tab::Map | Tab::Inventory) || self.help);
        let [tabs, pinned, rule, head, body, foot] = Layout::vertical([
            Constraint::Length(1),
            Constraint::Length(proof_height),
            Constraint::Length(separator),
            Constraint::Length(title_height),
            Constraint::Min(1),
            Constraint::Length(1),
        ])
        .areas(area);
        self.body = body;
        f.render_widget(Paragraph::new(context).wrap(wrap), pinned);
        f.render_widget(divider(rule.width), rule);
        let mut names = vec![];
        let mut x = 0;
        for (tab, label) in
            [Tab::Goals, Tab::Inventory, Tab::Map]
                .into_iter()
                .zip(if area.width >= 29 {
                    [" 1 Goals ", " 2 Inventory ", " 3 Map "]
                } else if area.width >= 19 {
                    ["1 Goals", " 2 Inv", " 3 Map"]
                } else {
                    [" 1 ", " 2 ", " 3 "]
                })
        {
            x += label.len() as u16;
            self.tabs.push((x, tab));
            names.push(Span::styled(
                label,
                if self.tab == tab {
                    Style::new().bold().reversed().cyan()
                } else {
                    Style::new().gray()
                },
            ));
        }
        f.render_widget(Line::from(names), tabs);
        let mut content = vec![];
        let mut targets = vec![];
        let mut heading = ws.manifest.game.clone();
        let mut footer = vec![("[?] Help", "help"), ("[q] Quit", "quit")];
        let query;
        let mut pick = None;
        if self.help {
            lines(&mut content, HELP, Color::Reset);
            footer = vec![("[Esc] Back", "back")]
        } else if let Some(doc) = &self.detail {
            content = doc.clone();
            footer = vec![("[Esc] Inventory", "back")]
        } else if let Some(reason) = &self.failure
            && self.tab != Tab::Map
        {
            lines(&mut content, "Check failed", Color::LightRed);
            lines(&mut content, reason, Color::Reset);
            footer = vec![("[r] Retry", "retry"), ("[q] Quit", "quit")];
        } else if self.tab == Tab::Map {
            let at_top = self.world.is_none() || world_map::order(&ws.manifest).len() == 1;
            let (back, command) = if at_top {
                ("‹ Games", "games")
            } else {
                ("‹ Map", "back")
            };
            self.breadcrumb = Some((
                Rect::new(head.x, head.y, Line::raw(back).width() as u16, 1),
                command,
            ));
            let local = if self.checked.is_none() {
                ws.progress().ok()
            } else {
                None
            };
            if let Some(progress) = self
                .checked
                .as_ref()
                .map(|c| &c.progress)
                .or(local.as_ref())
            {
                if let Some(world) = &self.world {
                    let levels: Vec<_> = ws
                        .manifest
                        .files
                        .iter()
                        .filter(|f| &f.world == world)
                        .collect();
                    self.selected = self.selected.min(levels.len().saturating_sub(1));
                    let active = self.active_level(ws);
                    let done = levels.iter().filter(|f| progress.done(f)).count();
                    heading = format!(
                        "{back}   {} WORLD  {done}/{}",
                        world.to_uppercase(),
                        levels.len()
                    );
                    for (i, level) in levels.iter().enumerate() {
                        let selected = i == self.selected;
                        let done = progress.done(level);
                        let available = progress.available(&ws.manifest, level);
                        let mark = if selected {
                            "›"
                        } else if done {
                            "✓"
                        } else if active.is_some_and(|f| f.path == level.path) {
                            "◉"
                        } else if available {
                            "·"
                        } else {
                            "○"
                        };
                        let style = if selected {
                            Style::new().bold().light_blue()
                        } else if done {
                            Style::new().green()
                        } else if available {
                            Style::new().light_blue()
                        } else {
                            Style::new().dark_gray()
                        };
                        let text = Line::styled(
                            format!(
                                "{mark} {:02} {}{}",
                                level.level,
                                title(level.title.as_deref().unwrap_or("Level")),
                                if done && selected { "  ✓" } else { "" }
                            ),
                            style,
                        );
                        let h = Paragraph::new(text.clone())
                            .wrap(wrap)
                            .line_count(body.width);
                        if selected {
                            pick = Some((targets.len(), h));
                        }
                        targets.extend(std::iter::repeat_n(Some(i), h));
                        content.push(text);
                    }
                    footer = vec![("[Esc] Back", "back"), ("[Enter] Open", "select")];
                } else {
                    let mut map = world_map::draw(
                        &ws.manifest,
                        progress,
                        self.active_level(ws).map_or("", |f| &f.world),
                        self.selected,
                        body.width,
                    );
                    let mode = if map.focused { " · FOCUS" } else { "" };
                    heading = format!("{back}   WORLD MAP{mode} · {}", ws.manifest.game);
                    let bounds = map.bounds(self.selected);
                    pick = Some((bounds.y as usize, bounds.height as usize));
                    if body.width >= 40 {
                        let legend = map.legend(body.width);
                        map.lines.push(Line::default());
                        map.lines.push(legend);
                    }
                    content = std::mem::take(&mut map.lines);
                    self.map = Some(map);
                }
            } else {
                lines(&mut content, "Cannot read progress", Color::LightRed);
            }
            if at_top {
                footer = vec![
                    ("[g] Games", "games"),
                    ("[Enter] Open", "select"),
                    ("[Esc] Back", "back"),
                ];
            }
        } else if let Some(c) = &self.checked {
            if self.tab == Tab::Goals {
                content = self.inspector.draw(c);
                let guide = self.guide.get_or_insert_with(|| guide(c));
                let jump = self.jump.take();
                if !guide.lines.is_empty() && !(checking && c.result.solved()) {
                    if !content.is_empty() {
                        content.push(divider(body.width));
                    }
                    let start = content.len();
                    content.extend(guide.lines.iter().cloned());
                    if let Some(jump) = jump {
                        let line = match jump {
                            Jump::Guide => start,
                            Jump::Hint => start + guide.last_revealed,
                        };
                        self.scroll = Paragraph::new(content[..line].to_vec())
                            .wrap(wrap)
                            .line_count(body.width);
                    }
                }
                footer = if slow {
                    vec![
                        ("Checking…", ""),
                        ("[?] Help", "help"),
                        ("[q] Quit", "quit"),
                    ]
                } else if checking && c.result.solved() {
                    footer
                } else if c.unsaved {
                    vec![("Save to finish ·", ""), ("[?] Help", "help")]
                } else if c.result.solved() {
                    vec![
                        ("[n] Next", "next"),
                        ("[3] Map", "map"),
                        ("[q] Quit", "quit"),
                    ]
                } else {
                    vec![
                        ("[h] Hint", "hint"),
                        ("[?] Help", "help"),
                        ("[q] Quit", "quit"),
                    ]
                };
            } else {
                let view =
                    inventory_view::draw(c, &self.index, &self.filter, self.selected, body.width);
                self.selected = view.selected;
                let count = view.count;
                let noun = if count == 1 { "item" } else { "items" };
                heading = format!(
                    "{} · {count} {noun}{}",
                    ws.manifest.game,
                    self.index.status()
                );
                footer = if self.search {
                    query = format!("/ {}▏", self.filter);
                    vec![(query.as_str(), "")]
                } else {
                    let mut buttons = vec![("[/] Search", "search")];
                    if !self.filter.is_empty() {
                        buttons.push((self.filter.as_str(), ""));
                    }
                    buttons.push(("[Enter] Docs", "select"));
                    buttons
                };
                content = view.lines;
                targets = view.targets;
                pick = view.pick;
            }
        } else if slow {
            lines(&mut content, "Checking…", Color::DarkGray);
        }
        let mut paragraph = Paragraph::new(content).wrap(wrap);
        if slow && self.checked.is_some() && !self.help && self.tab == Tab::Goals {
            paragraph = paragraph.dim();
        }
        let height = body.height as usize;
        if let Some((start, len)) = pick {
            self.scroll = self
                .scroll
                .min(start)
                .max((start + len.min(height)).saturating_sub(height))
        }
        let paragraph_height = paragraph.line_count(body.width);
        self.scroll = self
            .scroll
            .min(paragraph_height.saturating_sub(height))
            .min(u16::MAX as usize);
        self.hits = targets.into_iter().skip(self.scroll).take(height).collect();
        f.render_widget(
            Line::styled(clean(&heading), Style::new().cyan().bold()),
            head,
        );
        f.render_widget(paragraph.scroll((self.scroll as u16, 0)), body);
        let more = paragraph_height > self.scroll + height;
        let arrows = match (self.scroll > 0, more) {
            (true, true) => "↑↓ ",
            (true, false) => "↑ ",
            (false, true) => "↓ ",
            _ => "",
        };
        let footer = if self.error.is_empty() {
            // Measure the same spans we render, in terminal cells (not UTF-8 bytes).
            let mut line = Line::from(arrows);
            for (i, (label, command)) in footer.into_iter().enumerate() {
                if i > 0 {
                    line.push_span("   ");
                }
                let start = line.width();
                line.push_span(label);
                let end = line.width().min(foot.width as usize);
                if !command.is_empty() && start < end {
                    let hit = Rect::new(foot.x + start as u16, foot.y, (end - start) as u16, 1);
                    self.footer_hits.push((hit, command));
                }
            }
            line.gray()
        } else {
            Line::styled(clean(&self.error), Color::LightRed)
        };
        f.render_widget(footer, foot);
    }
}
impl Dock {
    fn input(&mut self, e: Event) -> &'static str {
        match e {
            Event::Key(key) if key.kind != KeyEventKind::Release => {
                if key.modifiers.contains(KeyModifiers::CONTROL)
                    && matches!(key.code, Key::Char('c' | 'd'))
                {
                    return "quit";
                }
                if self.search {
                    match key.code {
                        Key::Esc => {
                            self.search = false;
                            self.filter.clear()
                        }
                        Key::Enter => self.search = false,
                        Key::Backspace => {
                            self.filter.pop();
                        }
                        Key::Char(c) if !c.is_control() => self.filter.push(c),
                        _ => {}
                    }
                    self.selected = 0;
                    return "";
                }
                match key.code {
                    Key::Char('q') => "quit",
                    Key::Char('1') => "goals",
                    Key::Char('4') => "guide",
                    Key::Char('P') => "pin",
                    Key::Char('o') => "outline",
                    Key::Char('[') => "earlier",
                    Key::Char(']') => "later",
                    Key::Char('2') => "inventory",
                    Key::Char('3') => "map",
                    Key::Char('g') => "games",
                    Key::Char('?') => "help",
                    Key::Char('n') => "next",
                    Key::Char('p') => "previous",
                    Key::Char('r') => "retry",
                    Key::Char('h') => "hint",
                    Key::Char('/') => "search",
                    Key::Tab => "cycle",
                    Key::Up | Key::Char('k') => "up",
                    Key::Down | Key::Char('j') => "down",
                    Key::Left => "left",
                    Key::Right => "right",
                    Key::Enter => "select",
                    Key::Esc => "back",
                    _ => "",
                }
            }
            Event::Mouse(e) => match e.kind {
                Mouse::ScrollDown => "down",
                Mouse::ScrollUp => "up",
                Mouse::Down(MouseButton::Left) if e.row == 0 => match self
                    .tabs
                    .iter()
                    .find(|(end, _)| e.column < *end)
                    .map(|v| v.1)
                {
                    Some(Tab::Goals) => "goals",
                    Some(Tab::Inventory) => "inventory",
                    Some(Tab::Map) => "map",
                    _ => "",
                },
                Mouse::Down(MouseButton::Left)
                    if self
                        .breadcrumb
                        .is_some_and(|(rect, _)| rect.contains(Position::new(e.column, e.row))) =>
                {
                    self.breadcrumb.unwrap().1
                }
                Mouse::Down(MouseButton::Left)
                    if self.body.contains(Position::new(e.column, e.row)) =>
                {
                    let row = e.row - self.body.y;
                    let hit = if let Some(map) = &self.map {
                        map.hit(
                            e.column - self.body.x,
                            row.saturating_add(self.scroll as u16),
                        )
                    } else {
                        self.hits.get(row as usize).copied().flatten()
                    };
                    if let Some(i) = hit {
                        self.selected = i;
                        "select"
                    } else {
                        ""
                    }
                }
                Mouse::Down(MouseButton::Left) => self
                    .footer_hits
                    .iter()
                    .find(|(area, _)| area.contains(Position::new(e.column, e.row)))
                    .map_or("", |(_, command)| *command),
                _ => "",
            },
            _ => "",
        }
    }
    async fn action(&mut self, cmd: &str, ws: &Workspace, client: &mut Client) -> Result<()> {
        self.error.clear();
        match cmd {
            "chat" | "goals" => self.switch(Tab::Goals),
            "guide" | "hint" => {
                self.switch(Tab::Goals);
                self.jump = Some(Jump::Guide);
                if cmd == "hint" {
                    client.send(json!({"hint":true})).await?;
                }
            }
            "pin" | "outline" | "earlier" | "later" => {
                self.switch(Tab::Goals);
                let c = self.checked.as_ref().context("Waiting for Lean")?;
                match cmd {
                    "pin" => self.inspector.toggle_pin(c),
                    "outline" => self.inspector.outline = !self.inspector.outline,
                    _ => self.inspector.step(cmd == "later"),
                }
            }
            "inventory" => self.switch(Tab::Inventory),
            "map" => self.open_map(ws),
            "cycle" => match self.tab {
                Tab::Goals => self.switch(Tab::Inventory),
                Tab::Inventory => self.open_map(ws),
                Tab::Map => self.switch(Tab::Goals),
            },
            "help" => {
                self.help = !self.help;
                self.scroll = 0
            }
            "search" if self.listing() && self.tab == Tab::Inventory => {
                self.search = true;
                if let Some(c) = &self.checked {
                    self.index.start(ws, c);
                }
            }
            "back" => {
                self.scroll = 0;
                if self.help {
                    self.help = false
                } else if self.detail.take().is_none() {
                    if let Some(world) = self.world.take() {
                        let worlds = world_map::order(&ws.manifest);
                        if worlds.len() == 1 {
                            self.switch(Tab::Goals);
                        } else {
                            self.selected = worlds.iter().position(|&w| w == world).unwrap_or(0);
                        }
                    } else if self.tab == Tab::Inventory && !self.filter.is_empty() {
                        self.filter.clear();
                        self.selected = 0
                    } else {
                        self.switch(Tab::Goals)
                    }
                }
            }
            "up" | "down" | "left" | "right" if self.map.is_some() => {
                self.selected = self.map.as_ref().unwrap().step(self.selected, cmd);
            }
            "up" | "down" => {
                let row = if self.listing() {
                    &mut self.selected
                } else {
                    &mut self.scroll
                };
                *row = if cmd == "up" {
                    row.saturating_sub(1)
                } else {
                    row.saturating_add(1)
                }
            }
            "retry" => client.send(json!({"retry":true})).await?,
            "next" | "previous" => {
                let c = self.checked.as_ref().context("Waiting for Lean")?;
                match neighbor(ws, c, cmd == "next") {
                    Ok(f) => {
                        client.send(json!({"focus":f.path})).await?;
                        self.switch(Tab::Goals)
                    }
                    Err(e) => {
                        if cmd == "next" {
                            self.open_map(ws)
                        }
                        return Err(e);
                    }
                }
            }
            "select" if self.listing() => {
                if self.tab == Tab::Inventory {
                    let c = self.checked.as_ref().context("Waiting for Lean")?;
                    self.detail = Some(
                        inventory_view::detail(ws, c, &self.index, &self.filter, self.selected)
                            .await?,
                    );
                    self.search = false;
                    self.scroll = 0;
                } else if let Some(world) = &self.world {
                    let level = ws
                        .manifest
                        .files
                        .iter()
                        .filter(|f| f.world == *world)
                        .nth(self.selected)
                        .context("No level")?;
                    client.send(json!({"focus":level.path})).await?;
                    self.switch(Tab::Goals);
                } else {
                    let worlds = world_map::order(&ws.manifest);
                    let name = *worlds.get(self.selected).context("No world")?;
                    let local = if self.checked.is_none() {
                        Some(ws.progress()?)
                    } else {
                        None
                    };
                    let progress = self
                        .checked
                        .as_ref()
                        .map(|c| &c.progress)
                        .or(local.as_ref())
                        .context("Missing progress")?;
                    let levels: Vec<_> = ws
                        .manifest
                        .files
                        .iter()
                        .filter(|f| f.world == name)
                        .collect();
                    if !levels.iter().any(|f| progress.available(&ws.manifest, f)) {
                        let missing = ws
                            .manifest
                            .edges
                            .iter()
                            .filter(|(a, b)| {
                                b == name
                                    && ws
                                        .manifest
                                        .files
                                        .iter()
                                        .filter(|f| f.world == *a)
                                        .any(|f| !progress.done(f))
                            })
                            .map(|(a, _)| a.as_str())
                            .collect::<Vec<_>>();
                        anyhow::bail!("Needs {}", missing.join(" + "));
                    }
                    self.world = Some(name.to_string());
                    self.selected = levels
                        .iter()
                        .position(|f| f.path == self.active_path)
                        .or_else(|| {
                            levels.iter().position(|f| {
                                !progress.done(f) && progress.available(&ws.manifest, f)
                            })
                        })
                        .unwrap_or(0);
                    self.scroll = 0;
                }
            }
            _ => {}
        }
        Ok(())
    }
    fn receive(&mut self, msg: Value) -> Result<()> {
        if msg.get("checked").is_none() && msg.get("cursor").is_some() {
            if self.check_notice_at.is_none()
                && self.version.is_some()
                && msg["path"] == self.active_path
                && msg["version"].as_i64() == self.version
                && self
                    .inspector
                    .follow(serde_json::from_value(msg["cursor"].clone())?)
                && self.tab == Tab::Goals
                && !self.help
            {
                self.scroll = 0;
            }
            return Ok(());
        }
        if let Some(path) = msg["path"].as_str() {
            if path != self.active_path {
                self.check_notice_at = None;
                self.inspector = Inspector::default();
            }
            self.version = msg["version"].as_i64();
            self.active_path = path.into();
        }
        if let Some(e) = msg["error"].as_str() {
            if msg["path"].is_string() || self.checked.is_none() {
                self.failure = Some(e.into());
                self.checked = None;
                self.check_notice_at = None;
                self.error.clear();
            } else {
                self.error = e.into();
            }
            return Ok(());
        }
        self.error.clear();
        self.failure = None;
        if self
            .checked
            .as_ref()
            .is_some_and(|c| msg["path"] != c.file.path)
        {
            self.checked = None;
            self.switch(Tab::Goals);
        }
        if msg["checked"].is_null() {
            // Repeated edits on one level are one continuous wait.
            self.check_notice_at
                .get_or_insert_with(|| Instant::now() + CHECK_NOTICE_DELAY);
        } else {
            self.check_notice_at = None;
            let c = serde_json::from_value(msg["checked"].clone())?;
            self.inspector
                .update(&c, serde_json::from_value(msg["cursor"].clone())?);
            self.checked = Some(c);
            self.guide = None;
            if self.tab == Tab::Goals && !self.help {
                self.scroll = 0;
                if msg["revealed"] == true {
                    self.jump = Some(Jump::Hint);
                }
            }
        }
        Ok(())
    }
}
struct Restore;
impl Drop for Restore {
    fn drop(&mut self) {
        let _ = execute!(stdout(), DisableMouseCapture);
        let _ = ratatui::try_restore();
    }
}
// A launcher owns stdin only until the user picks a game. Poll synchronously
// so a background reader cannot steal the first keystroke from Neovim or the dock.
pub async fn pick(
    library: &Path,
    trust: &Path,
    server: &str,
) -> Result<Option<(Workspace, String)>> {
    anyhow::ensure!(
        crate::terminal::interactive(),
        "Game map needs a terminal; use lean4game ls or lean4game open GAME"
    );
    let mut map = GameMap::load(library, trust, server, None).await?;
    let mut term = ratatui::try_init()?;
    let _restore = Restore;
    execute!(stdout(), EnableMouseCapture)?;
    loop {
        term.draw(|f| map.draw(f))?;
        let command = map.input(event::read()?);
        match map.action(command) {
            Choice::Browse => (),
            Choice::Cancel => return Ok(None),
            Choice::Open(id) => match Workspace::open_mapped(library, trust, server, &id).await {
                Ok(selection) => return Ok(Some(selection)),
                Err(e) => map.error = e.to_string(),
            },
        }
    }
}
pub async fn run(ws: &mut Workspace, client: &mut Client) -> Result<()> {
    let mut term = ratatui::try_init()?;
    let _restore = Restore;
    execute!(stdout(), EnableMouseCapture)?;
    let (tx, mut events) = mpsc::channel(32);
    std::thread::spawn(move || {
        while !tx.is_closed() {
            match event::poll(Duration::from_millis(200)) {
                Ok(false) => continue,
                Ok(true) => match event::read() {
                    Ok(e) => {
                        if tx.blocking_send(e).is_err() {
                            break;
                        }
                    }
                    Err(_) => break,
                },
                Err(_) => break,
            }
        }
    });
    let mut state = Dock::default();
    let mut games: Option<GameMap> = None;
    loop {
        // Wake once for a slow check. A result can repaint immediately at any time.
        let now = Instant::now();
        let notice = state.check_notice_at.filter(|&at| at > now);
        term.draw(|f| match &mut games {
            Some(map) => map.draw(f),
            None => state.draw(f, ws, now),
        })?;
        let command = tokio::select! {
            _=tokio::time::sleep_until(notice.unwrap_or(now)), if notice.is_some()=>continue,
            _=state.index.finish(), if state.index.loading()=>{continue;}
            e=events.recv()=>{
                let event = e.context("Terminal closed")?;
                match &mut games {
                    Some(map) => map.input(event),
                    None => state.input(event),
                }.to_string()
            },
            e=client.events.recv()=>{let msg=e.context("Coordinator closed")?;
                if let Some(id) = msg["gameChanged"].as_str() {
                    client.changed(ws, id)?;
                    games = None;
                    state = Dock::default();
                    state.active_path = ws.resume_path()?;
                    state.open_map(ws);
                    continue;
                }
                if msg["refresh"] == true { *ws=ws.reload()?;state=Dock::default();games=None;continue; }
                if let Some(map) = &mut games && !msg["path"].is_string() && let Some(error) = msg["error"].as_str() {
                    map.error = error.to_owned();
                    continue;
                }
                if let Some(cmd)=msg["command"].as_str(){cmd.to_owned()}else{
                    let cursor_only = msg.get("checked").is_none() && msg.get("cursor").is_some();
                    state.receive(msg)?;
                    if cursor_only {continue;}
                    if state.tab == Tab::Inventory && (state.search || !state.filter.is_empty()) && let Some(c) = &state.checked {state.index.start(ws,c);}
                    continue
                }}
        };
        if command == "quit" {
            break;
        }
        if let Some(map) = &mut games {
            match map.action(&command) {
                Choice::Browse => (),
                Choice::Cancel => games = None,
                Choice::Open(id) if id == ws.manifest.game => {
                    games = None;
                    state.open_map(ws);
                }
                Choice::Open(id) => {
                    if let Err(e) = crate::terminal::switch_game(ws, client, &id).await {
                        map.error = e.to_string();
                    }
                }
            }
            continue;
        }
        if command == "games" {
            state.error.clear();
            match GameMap::load(
                ws.library(),
                ws.trust(),
                &ws.manifest.server,
                Some(&ws.manifest.game),
            )
            .await
            {
                Ok(map) => games = Some(map),
                Err(e) => state.error = e.to_string(),
            }
            continue;
        }
        if !command.is_empty()
            && let Err(e) = state.action(&command, ws, client).await
        {
            state.error = e.to_string()
        }
    }
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    use ratatui::backend::TestBackend;
    fn fixture() -> (Workspace, Dock) {
        let file = json!({"world":"W","path":"W/01.leangame","level":1});
        let ws = Workspace {
            root: Default::default(),
            pin: Default::default(),
            manifest: serde_json::from_value(
                json!({"version":2,"game":"testgame","server":"http://localhost","files":[file]}),
            )
            .unwrap(),
        };
        let mut dock = Dock::default();
        dock.receive(json!({"path":"W/01.leangame","checked":{
            "file":file,"unsaved":false,"text":"", "document":{"tactics":[],"lines":[]},
            "data":{"tactics":[{"name":"rw","altTitle":"This description is long enough for two lines"},{"name":"secret","locked":true}]},
            "result":{"completed":false,"completedWithWarnings":false,"steps":[{"tactic":"","diagnostics":[],"goals":[{"type":"x = 𝕏","hyps":[],"hints":[{"hidden":true,"text":"secret"},{"hidden":false,"text":"try rw"}]}]}]},"progress":{"data":{}}}})).unwrap();
        (ws, dock)
    }
    fn render(ws: &Workspace, d: &mut Dock, w: u16, h: u16) -> String {
        render_at(ws, d, w, h, Instant::now())
    }
    fn render_at(ws: &Workspace, d: &mut Dock, w: u16, h: u16, now: Instant) -> String {
        let mut terminal = Terminal::new(TestBackend::new(w, h)).unwrap();
        terminal.draw(|f| d.draw(f, ws, now)).unwrap();
        terminal
            .backend()
            .buffer()
            .content
            .iter()
            .map(|v| v.symbol())
            .collect()
    }
    fn click(dock: &mut Dock, column: u16, row: u16) -> &'static str {
        dock.input(Event::Mouse(event::MouseEvent {
            kind: Mouse::Down(MouseButton::Left),
            column,
            row,
            modifiers: KeyModifiers::NONE,
        }))
    }

    #[test]
    fn goal_buttons_follow_the_rendered_labels() {
        let (ws, mut dock) = fixture();
        let screen = render(&ws, &mut dock, 40, 20);
        assert!(screen.contains("[h] Hint   [?] Help   [q] Quit"));
        assert_eq!(click(&mut dock, 5, 19), "hint");
        assert_eq!(click(&mut dock, 9, 19), "");
        for col in 11..19 {
            assert_eq!(click(&mut dock, col, 19), "help");
        }
        assert_eq!(click(&mut dock, 27, 19), "quit");
        dock.help = true;
        render(&ws, &mut dock, 40, 20);
        assert_eq!(click(&mut dock, 7, 19), "back");
        assert_eq!(click(&mut dock, 16, 19), "");

        dock.help = false;
        let mut c = dock.checked.take().unwrap();
        c.result.completed = true;
        c.result.steps[0].goals.clear();
        c.data["conclusion"] = json!("A long guide. ".repeat(50));
        dock.receive(json!({"path":c.file.path,"checked":c}))
            .unwrap();
        let screen = render(&ws, &mut dock, 40, 10);
        assert!(screen.contains("↓ [n] Next   [3] Map"));
        assert_eq!(click(&mut dock, 0, 9), "");
        for col in 2..10 {
            assert_eq!(click(&mut dock, col, 9), "next");
        }
        assert_eq!(click(&mut dock, 18, 9), "map");
        render(&ws, &mut dock, 12, 10);
        assert_eq!(click(&mut dock, 18, 9), "");
        render(&ws, &mut dock, 8, 10);
        assert_eq!(click(&mut dock, 6, 9), "");
    }

    #[test]
    fn three_tab_targets_and_guide_share_the_goals_page() {
        let (ws, mut dock) = fixture();
        for (width, inv, map, end) in [(14, 3, 6, 9), (26, 7, 13, 19), (42, 9, 22, 29)] {
            let screen = render(&ws, &mut dock, width, 18);
            assert_eq!(click(&mut dock, 1, 0), "goals");
            assert_eq!(click(&mut dock, inv, 0), "inventory");
            assert_eq!(click(&mut dock, map, 0), "map");
            assert_eq!(click(&mut dock, end, 0), "");
            let goals = screen.find("⊢ x = 𝕏").unwrap();
            let guide = screen.find("LEVEL GUIDE").unwrap();
            assert!(screen[..guide].ends_with(&"┄".repeat(width as usize)));
            assert!(goals < guide && guide < screen.find("try rw").unwrap());
            assert!(!screen.contains("secret"));
        }
    }

    #[test]
    fn guide_and_hint_jumps_account_for_wrapping_and_only_run_once() {
        let (ws, mut dock) = fixture();
        let c = dock.checked.as_mut().unwrap();
        c.data["introduction"] = json!("Long **introduction**. ".repeat(30));
        let goal = &mut c.result.steps[0].goals[0];
        goal.ty = "the goal ".repeat(40);
        goal.hints[0].text = format!("First revealed line. {}", "More text. ".repeat(50));
        let mut update = json!({"path":c.file.path,"checked":c, "revealed":true});
        update["checked"]["progress"]["data"] = json!({"W":{"1":{"proof":[],"help":[0]}}});
        let first_row = |d: &mut Dock| {
            let screen = render(&ws, d, 24, 9);
            screen
                .chars()
                .skip(24 * d.body.y as usize)
                .take(24)
                .collect::<String>()
        };
        assert!(first_row(&mut dock).starts_with("⊢ the goal"));
        dock.jump = Some(Jump::Guide);
        assert!(first_row(&mut dock).starts_with("LEVEL GUIDE"));
        dock.scroll += 1;
        assert!(first_row(&mut dock).starts_with("Long introduction."));
        dock.receive(update).unwrap();
        assert!(first_row(&mut dock).starts_with("First revealed line."));
        dock.switch(Tab::Goals);
        assert!(first_row(&mut dock).starts_with("⊢ the goal"));
    }

    #[test]
    fn no_empty_guide_or_unsaved_rewards() {
        let (ws, mut dock) = fixture();
        let c = dock.checked.as_mut().unwrap();
        c.result.steps[0].goals.clear();
        c.result.completed = true;
        c.unsaved = true;
        c.data = json!({"introduction":"  ","conclusion":"Done now", "tactics":[{"name":"rw","new":true}]});
        let mut saved = json!({"path":c.file.path,"checked":c});
        let preview = render(&ws, &mut dock, 50, 20);
        assert_eq!(preview.matches('┄').count(), 50); // Only the title divider.
        for hidden in ["LEVEL GUIDE", "No guidance", "Done now", "UNLOCKED"] {
            assert!(!preview.contains(hidden));
        }
        saved["checked"]["unsaved"] = json!(false);
        dock.receive(saved).unwrap();
        let done = render(&ws, &mut dock, 50, 20);
        for text in ["✓ No goals", "UNLOCKED", "rw", "LEVEL GUIDE", "Done now"] {
            assert!(done.contains(text), "{done}");
        }
        dock.receive(json!({"path":"W/01.leangame","checked":null}))
            .unwrap();
        let pending = render(&ws, &mut dock, 50, 20);
        assert!(!pending.contains("UNLOCKED") && !pending.contains("Done now"));
    }

    #[test]
    fn footer_messages_and_filters_are_not_buttons() {
        let (ws, mut dock) = fixture();
        dock.checked.as_mut().unwrap().unsaved = true;
        render(&ws, &mut dock, 48, 20);
        assert_eq!(click(&mut dock, 4, 19), "");
        assert_eq!(click(&mut dock, 24, 19), "help");
        dock.switch(Tab::Inventory);
        dock.filter = "数 [q] Quit".into();
        render(&ws, &mut dock, 48, 20);
        assert_eq!(click(&mut dock, 6, 19), "search");
        assert_eq!(click(&mut dock, 17, 19), "");
        assert_eq!(click(&mut dock, 27, 19), "select");
        dock.error = "No level".into();
        render(&ws, &mut dock, 48, 20);
        assert_eq!(click(&mut dock, 6, 19), "");
        assert_eq!(click(&mut dock, 27, 19), "");
    }

    #[test]
    fn first_check_uses_the_level_header_and_only_slow_checks_show_a_notice() {
        let (mut ws, fixture) = fixture();
        let mut c = fixture.checked.unwrap();
        c.file.title = Some("**Rewrite**".into());
        ws.manifest.files[0] = c.file.clone();
        let mut dock = Dock::default();
        assert!(!render(&ws, &mut dock, 40, 12).contains("Checking"));
        dock.receive(json!({"path":c.file.path,"checked":null}))
            .unwrap();
        let at = dock.check_notice_at.unwrap();
        let early = render_at(&ws, &mut dock, 40, 12, at - Duration::from_millis(1));
        let body = dock.body;
        assert!(early.contains("W / 01 · Rewrite"));
        assert!(!early.contains("Checking") && !early.contains("testgame"));
        let slow = render_at(&ws, &mut dock, 40, 12, at);
        assert!(!slow.contains("http"));
        let row: String = slow.chars().skip(40 * body.y as usize).take(40).collect();
        assert_eq!(row.trim(), "Checking…");
        assert_eq!(
            slow,
            render_at(&ws, &mut dock, 40, 12, at + Duration::from_secs(30))
        );
        dock.receive(json!({"path":c.file.path,"checked":c}))
            .unwrap();
        let ready = render(&ws, &mut dock, 40, 12);
        assert!(ready.contains("W / 01 · Rewrite") && ready.contains("⊢ x = 𝕏"));
        assert!(!ready.contains("Checking"));
        assert_eq!(body, dock.body);
    }

    #[test]
    fn quick_edits_keep_goals_in_place_but_navigation_never_reuses_them() {
        let (mut ws, mut dock) = fixture();
        let before = render(&ws, &mut dock, 40, 15);
        let pending = json!({"path":"W/01.leangame","checked":null});
        dock.receive(pending.clone()).unwrap();
        let at = dock.check_notice_at.unwrap();
        dock.receive(pending).unwrap();
        assert_eq!(dock.check_notice_at, Some(at));
        assert_eq!(
            before,
            render_at(&ws, &mut dock, 40, 15, at - CHECK_NOTICE_DELAY)
        );
        let slow = render_at(&ws, &mut dock, 40, 15, at);
        assert!(slow.contains("Checking…") && slow.contains("⊢ x = 𝕏"));
        let mut next = ws.manifest.files[0].clone();
        next.level = 2;
        next.path = "W/02.leangame".into();
        ws.manifest.files.push(next.clone());
        dock.receive(json!({"path":next.path,"checked":null}))
            .unwrap();
        let next_at = dock.check_notice_at.unwrap();
        let screen = render_at(&ws, &mut dock, 24, 7, next_at - CHECK_NOTICE_DELAY);
        assert!(screen.contains("W / 02") && !screen.contains("⊢ x = 𝕏"));
    }

    #[test]
    fn editing_a_solution_immediately_retires_its_completion_badge_and_next_button() {
        let (ws, mut dock) = fixture();
        let c = dock.checked.as_mut().unwrap();
        c.result.completed = true;
        c.result.steps[0].goals.clear();
        assert!(render(&ws, &mut dock, 40, 15).contains("✓ Completed"));
        dock.receive(json!({"path":"W/01.leangame","checked":null}))
            .unwrap();
        let at = dock.check_notice_at.unwrap();
        let screen = render_at(&ws, &mut dock, 40, 15, at - CHECK_NOTICE_DELAY);
        assert!(screen.contains("Previous result"));
        assert!(!screen.contains("Completed") && !screen.contains("Next"));
        assert_ne!(click(&mut dock, 5, 14), "next");
    }

    #[test]
    fn failed_check_replaces_notice_until_retry() {
        let (ws, mut dock) = fixture();
        dock.receive(json!({"path":"W/01.leangame","error":"Lean unavailable"}))
            .unwrap();
        let error = render(&ws, &mut dock, 40, 9);
        assert!(
            error.contains("Lean unavailable")
                && error.contains("Retry")
                && !error.contains("Checking")
        );
        dock.receive(json!({"path":"W/01.leangame","checked":null}))
            .unwrap();
        let at = dock.check_notice_at.unwrap();
        let retry = render_at(&ws, &mut dock, 40, 9, at);
        assert!(retry.contains("Checking") && !retry.contains("unavailable"));
    }
    #[test]
    fn map_uses_local_progress_when_lean_is_unavailable() {
        let (mut ws, mut dock) = fixture();
        let dir = tempfile::tempdir().unwrap();
        ws.root = dir.path().into();
        std::fs::create_dir(ws.root.join(".lean4game")).unwrap();
        dock.receive(json!({"path":"W/01.leangame","error":"Unavailable"}))
            .unwrap();
        dock.open_map(&ws);
        assert!(render(&ws, &mut dock, 46, 15).contains("W WORLD  0/1"));
        dock.switch(Tab::Goals);
        assert!(render(&ws, &mut dock, 46, 15).contains("Unavailable"));
    }
    #[test]
    fn narrow_panels_and_wrapped_hits() {
        let (ws, mut dock) = fixture();
        let goals = render(&ws, &mut dock, 26, 9);
        assert!(goals.contains("⊢ x = 𝕏") && goals.contains("try rw") && !goals.contains("secret"));
        assert!(!goals.contains("4 Guide"));
        assert!(render(&ws, &mut dock, 8, 2).contains("Resize"));
        dock.switch(Tab::Inventory);
        let inv = render(&ws, &mut dock, 23, 10);
        assert!(inv.contains("1 item "));
        assert!(inv.contains("rw") && !inv.contains("secret") && inv.contains("Search"));
        assert_eq!(dock.hits[..3], [None, Some(0), Some(0)]);
        dock.filter = "x".into();
        let empty = render(&ws, &mut dock, 35, 10);
        assert!(empty.contains("0 items") && empty.contains("No available"));
        dock.open_map(&ws);
        let levels = render(&ws, &mut dock, 30, 9);
        assert!(levels.contains("W WORLD  0/1") && levels.contains("› 01 Level"));
    }

    #[test]
    fn cursor_is_relative_to_checked_text_and_cannot_cross_revisions() {
        let (ws, mut d) = fixture();
        let c = d.checked.as_mut().unwrap();
        c.text = "-- Header\n\n  have 𝕏 := by exact h\n\n  rw [𝕏]  \n".into();
        c.document = lean4game_core::Document::parse(&c.text, true);
        c.result.trace = Some(
            serde_json::from_value(json!({
                "goals":[{"hyps":[],"type":"Outer","hints":[]},
                    {"hyps":[],"type":"Inner","hints":[]},
                    {"hyps":[],"type":"Rewritten","hints":[]}],
                "frames":[{"start":[0,2],"stop":[0,23],"before":[0],"after":[0]},
                    {"start":[0,16],"stop":[0,23],"before":[1],"after":[]},
                    {"start":[1,2],"stop":[1,9],"before":[0],"after":[2]}]
            }))
            .unwrap(),
        );
        let view = json!({"path":c.file.path,"version":7,"checked":c,"cursor":[2,16]});
        d.receive(view.clone()).unwrap();
        let screen = render(&ws, &mut d, 60, 20);
        assert!(
            screen.contains("L3 · exact h")
                && screen.contains("⊢ Inner")
                && screen.contains("ENCLOSING"),
            "{screen}"
        );
        for (path, version) in [("W/01.leangame", 6), ("W/02.leangame", 7)] {
            d.receive(json!({"path":path,"version":version,"cursor":[4,3]}))
                .unwrap();
            assert!(render(&ws, &mut d, 60, 20).contains("L3 · exact h"));
        }
        d.inspector.toggle_pin(d.checked.as_ref().unwrap());
        d.receive(json!({"path":"W/01.leangame","version":7,"cursor":[3,0]}))
            .unwrap();
        let screen = render(&ws, &mut d, 60, 20);
        for expected in [
            "L5 · rw [𝕏]",
            "− ⊢ Outer",
            "+ ⊢ Rewritten",
            "PINNED · line 3",
            "⊢ Inner",
        ] {
            assert!(screen.contains(expected), "missing {expected}: {screen}");
        }
        let mut edit = view;
        edit["version"] = json!(8);
        edit["cursor"] = json!([5, 0]);
        d.receive(edit).unwrap();
        let screen = render(&ws, &mut d, 60, 20);
        assert!(screen.contains("PINNED") && !screen.contains("Rewritten"));
        d.inspector.toggle_pin(d.checked.as_ref().unwrap());
        d.inspector.step(false);
        assert!(render(&ws, &mut d, 60, 20).contains("L5 · rw"));
        d.inspector.step(false);
        assert!(render(&ws, &mut d, 60, 20).contains("L3 · exact h"));
        d.inspector.step(true);
        assert!(!render(&ws, &mut d, 60, 20).contains("PINNED"));
    }

    #[test]
    fn proof_steps_keep_nested_indentation_after_the_number() {
        let (ws, mut dock) = fixture();
        let result = &mut dock.checked.as_mut().unwrap().result;
        let mut step = result.steps[0].clone();
        step.goals.clear();
        for i in 1..=10 {
            step.tactic = match i {
                1 | 10 => "have h1 := by\n  have h11 := by\n    exact h\n  exact h11",
                2 => "· have h1 : a ^ 0 = 1 := by ring\n  have h2 : b ^ 0 = 1 := by ring\n  rw [h1, h2]\n  use 0 <;> ring",
                3 => "· rw [pow_succ, pow_succ]\n  exact mod_mul (a^d) (b^d) a b m hd h",
                _ => "skip",
            }
            .into();
            result.steps.push(step.clone());
        }
        dock.inspector.outline = true;
        let mut terminal = Terminal::new(TestBackend::new(48, 48)).unwrap();
        terminal
            .draw(|f| dock.draw(f, &ws, Instant::now()))
            .unwrap();
        let rows: Vec<_> = terminal
            .backend()
            .buffer()
            .content
            .chunks(48)
            .map(|row| row.iter().map(|c| c.symbol()).collect::<String>())
            .map(|line| line.trim_end().to_owned())
            .collect();
        let screen = rows.join("\n");
        assert!(
            screen
                .contains("1. have h1 := by\n     have h11 := by\n       exact h\n     exact h11")
        );
        assert!(screen.contains(concat!(
            "2. · have h1 : a ^ 0 = 1 := by ring\n",
            "     have h2 : b ^ 0 = 1 := by ring\n",
            "     rw [h1, h2]\n",
            "     use 0 <;> ring"
        )));
        assert!(screen.contains(concat!(
            "3. · rw [pow_succ, pow_succ]\n",
            "     exact mod_mul (a^d) (b^d) a b m hd h"
        )));
        assert!(
            screen.contains(
                "10. have h1 := by\n      have h11 := by\n        exact h\n      exact h11"
            )
        );
    }

    #[test]
    fn unlocked_uses_inventory_labels_for_the_statement_and_new_items() {
        let (ws, mut dock) = fixture();
        let c = dock.checked.as_mut().unwrap();
        c.result.completed = true;
        c.result.steps[0].goals.clear();
        c.data = json!({
            "statementName": "MyNat.zero_ne_one",
            "theorems": [
                {"name":"MyNat.zero_ne_one", "displayName":"zero_ne_one"},
                {"name":"MyNat.zero_ne_succ", "displayName":"zero_ne_succ", "new":true}
            ],
            "definitions": [{"name":"fallback", "displayName":"", "new":true}]
        });
        let chat = render(&ws, &mut dock, 58, 20);
        assert!(chat.contains("zero_ne_one · zero_ne_succ · fallback"));
        assert!(!chat.contains("MyNat."));
    }

    #[test]
    fn grouped_inventory_pins_goal_and_hits_statements_not_headers() {
        let (ws, mut d) = fixture();
        let c = d.checked.as_mut().unwrap();
        c.data = json!({"statementName":"MyNat.test","tactics":[{"name":"rw"},{"name":"secret","hidden":true}],"theorems":[{"name":"MyNat.add_comm","displayName":"add_comm","altTitle":"(a b : ℕ) : a * b = b * a"},{"name":"MyNat.foo","altTitle":"MyNat.succ a = a + 1"}],"definitions":[{"name":"MyNat.mul","displayName":"*"}]});
        d.switch(Tab::Inventory);
        let text = render(&ws, &mut d, 42, 24);
        for expected in [
            "⊢ x = 𝕏",
            "TACTICS",
            "rw  Rewrite using an equality",
            "THEOREMS",
            "add_comm",
            "a * b = b * a",
            "succ a = a + 1",
            "DEFINITIONS",
            "  *",
        ] {
            assert!(text.contains(expected), "missing {expected}: {text}");
        }
        assert!(!text.contains("secret") && !text.contains("· theorem"));
        assert_eq!(d.hits[..6], [None, Some(0), None, None, Some(1), Some(1)]);
        d.filter = "comm".into();
        let text = render(&ws, &mut d, 26, 14);
        assert!(!text.contains("TACTICS") && text.contains("add_comm"));
        assert_eq!(d.hits.last(), Some(&Some(0)));
        d.checked.as_mut().unwrap().data["theorems"][0] = json!({"name":"Other.succ"});
        d.filter = "foo".into();
        assert!(render(&ws, &mut d, 42, 14).contains("MyNat.succ a"));
    }
}
