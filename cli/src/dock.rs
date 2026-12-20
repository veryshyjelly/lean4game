//! The terminal owns only presentation state. Proofs, navigation and progress come from the coordinator.
use crate::{
    clean,
    coordinator::Client,
    editor::documentation,
    player::Checked,
    terminal::{inventory, label, neighbor},
    workspace::Workspace,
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
use std::{
    io::stdout,
    time::{Duration, Instant},
};
use tokio::sync::mpsc;

const HELP: &str = "1 Chat    2 Inventory    3 Map\nTab     Cycle tabs\n↑ ↓     Scroll or select\n← →     Prerequisite / successor\nEnter   Open selection\n/       Search inventory\nh       Reveal a hint\nn p     Next / previous level\nr       Retry Lean\nEsc     Back\nq       Quit";
#[derive(Default, PartialEq, Clone, Copy)]
enum Tab {
    #[default]
    Chat,
    Inventory,
    Map,
}
#[derive(Default)]
struct Dock {
    checked: Option<Checked>,
    checking: Option<Instant>,
    failure: Option<String>,
    tab: Tab,
    help: bool,
    search: bool,
    filter: String,
    detail: Option<String>,
    world: Option<String>,
    selected: usize,
    scroll: usize,
    error: String,
    // Row hit targets are calculated by the same pass that lays out wrapped text.
    hits: Vec<Option<usize>>,
    tabs: Vec<(u16, Tab)>,
}
fn title(text: &str) -> String {
    clean(text).replace(['`', '*'], "").replace('\n', " ")
}
fn lines(out: &mut Vec<Line<'static>>, s: &str, color: Color) {
    out.extend(clean(s).lines().map(|s| Line::styled(s.to_owned(), color)));
}
fn chat(c: &Checked) -> Vec<Line<'static>> {
    let mut out = vec![];
    let mut guide = vec![];
    if !c.result.solved()
        && let Some(s) = c.data["introduction"].as_str()
    {
        guide.push(s)
    }
    if let Some((index, step)) = c.result.current() {
        let mut reveal = c
            .progress
            .record(&c.file)
            .map_or(0, |r| r.help.iter().filter(|&&v| v == index).count());
        for (i, g) in step.goals.iter().enumerate() {
            if let Some(name) = &g.name {
                lines(&mut out, name, Color::Cyan)
            } else if step.goals.len() > 1 {
                lines(
                    &mut out,
                    &format!("Goal {} / {}", i + 1, step.goals.len()),
                    Color::Cyan,
                )
            }
            for h in &g.hyps {
                let val = h
                    .value
                    .as_ref()
                    .map(|v| format!(" := {v}"))
                    .unwrap_or_default();
                lines(
                    &mut out,
                    &format!("{} : {}{val}", h.names.join(" "), h.ty),
                    Color::Reset,
                )
            }
            lines(&mut out, &format!("⊢ {}", g.ty), Color::Yellow);
            for hint in &g.hints {
                if hint.hidden {
                    if i != 0 || reveal == 0 {
                        continue;
                    }
                    reveal -= 1;
                }
                guide.push(&hint.text)
            }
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
        lines(&mut out, &format!("\n{kind}{loc}\n{}", d.message), color);
    }
    if c.result.steps.len() > 1 {
        lines(&mut out, "\nPROOF STEPS", Color::Cyan);
        for (i, s) in c.result.steps.iter().enumerate() {
            let failed = s.diagnostics.iter().any(|d| d.severity == 1);
            let tactic = if i == 0 {
                "Initial goal".into()
            } else {
                format!("{i}. {}", s.tactic)
            };
            lines(
                &mut out,
                &tactic,
                if failed {
                    Color::LightRed
                } else {
                    Color::LightBlue
                },
            );
            if failed {
                lines(&mut out, "  ✗ Error", Color::LightRed)
            } else if s.goals.is_empty() {
                lines(&mut out, "  ✓ No goals", Color::Green)
            }
            for g in &s.goals {
                lines(&mut out, &format!("  ⊢ {}", g.ty), Color::DarkGray)
            }
        }
    }
    if c.result.solved() && !c.unsaved {
        if let Some(s) = c.data["conclusion"].as_str() {
            guide.push(s)
        }
        let earned = inventory(c, false)
            .into_iter()
            .filter(|(k, t)| {
                t["new"] == true || (*k == "theorem" && t["name"] == c.data["statementName"])
            })
            .filter_map(|(_, t)| t["name"].as_str())
            .collect::<Vec<_>>();
        if !earned.is_empty() {
            lines(&mut out, "\nUNLOCKED", Color::Cyan);
            lines(&mut out, &earned.join(" · "), Color::Green)
        }
    }
    if !guide.is_empty() {
        lines(&mut out, "\nGUIDE", Color::Magenta);
        lines(&mut out, &guide.join("\n\n"), Color::Reset)
    }
    out
}
fn worlds(ws: &Workspace) -> Vec<&str> {
    ws.manifest
        .files
        .iter()
        .filter(|f| f.level == 1)
        .map(|f| f.world.as_str())
        .collect()
}
fn items<'a>(c: &'a Checked, filter: &str) -> Vec<(&'static str, &'a Value)> {
    let q = filter.to_lowercase();
    inventory(c, false)
        .into_iter()
        .filter(|(_, t)| t["name"].as_str().unwrap().to_lowercase().contains(&q))
        .collect()
}
impl Dock {
    fn switch(&mut self, tab: Tab) {
        self.tab = tab;
        self.search = false;
        self.help = false;
        self.detail = None;
        self.world = None;
        self.scroll = 0;
        self.selected = 0;
    }
    fn listing(&self) -> bool {
        !self.help && self.tab != Tab::Chat && self.detail.is_none()
    }
    fn choices(&self, ws: &Workspace, c: &Checked) -> Vec<String> {
        match self.tab {
            Tab::Chat => vec![],
            Tab::Inventory => items(c, &self.filter)
                .iter()
                .map(|(kind, t)| {
                    let name = t["displayName"]
                        .as_str()
                        .unwrap_or_else(|| t["name"].as_str().unwrap());
                    let desc = t["altTitle"].as_str().unwrap_or("");
                    title(&format!("{name}  · {kind}  {desc}"))
                })
                .collect(),
            Tab::Map => {
                if let Some(world) = &self.world {
                    ws.manifest
                        .files
                        .iter()
                        .filter(|f| f.world == *world)
                        .map(|f| {
                            let mark = if c.progress.done(f) {
                                "✓"
                            } else if f.path == c.file.path {
                                "◉"
                            } else if c.progress.available(&ws.manifest, f) {
                                "◇"
                            } else {
                                "○"
                            };
                            format!(
                                "{mark} {:02}  {}",
                                f.level,
                                title(f.title.as_deref().unwrap_or("Level"))
                            )
                        })
                        .collect()
                } else {
                    worlds(ws)
                        .iter()
                        .map(|&world| {
                            let levels = ws
                                .manifest
                                .files
                                .iter()
                                .filter(|f| f.world == world)
                                .collect::<Vec<_>>();
                            let done = levels.iter().filter(|f| c.progress.done(f)).count();
                            let mark = if world == c.file.world {
                                "◉"
                            } else if done == levels.len() {
                                "✓"
                            } else if levels.iter().any(|l| c.progress.available(&ws.manifest, l)) {
                                "◇"
                            } else {
                                "○"
                            };
                            let next = ws
                                .manifest
                                .edges
                                .iter()
                                .filter(|(f, _)| f == world)
                                .map(|(_, to)| to.as_str())
                                .collect::<Vec<_>>();
                            let edges = if next.is_empty() {
                                String::new()
                            } else {
                                format!("  → {}", next.join(", "))
                            };
                            format!("{mark} {world}  {done}/{}{edges}", levels.len())
                        })
                        .collect()
                }
            }
        }
    }
    fn draw(&mut self, f: &mut Frame, ws: &Workspace) {
        let area = f.area();
        self.hits.clear();
        self.tabs.clear();
        if area.height < 5 || area.width < 12 {
            f.render_widget(Paragraph::new("Resize…"), area);
            return;
        }
        let [tabs, head, body, foot] = Layout::vertical([
            Constraint::Length(1),
            Constraint::Length(1),
            Constraint::Min(1),
            Constraint::Length(1),
        ])
        .areas(area);
        let mut names = vec![];
        let mut x = 0;
        for (tab, label) in
            [Tab::Chat, Tab::Inventory, Tab::Map]
                .into_iter()
                .zip(if area.width >= 28 {
                    [" 1 Chat ", " 2 Inventory ", " 3 Map "]
                } else if area.width >= 20 {
                    [" 1 Chat", " 2 Inv", " 3 Map"]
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
        let mut footer = "[?] Help   [q] Quit".to_string();
        let wrap = Wrap { trim: false };
        let mut pick = None;
        if self.help {
            lines(&mut content, HELP, Color::Reset);
            footer = "[Esc] Back".into()
        } else if let Some(doc) = &self.detail {
            lines(&mut content, doc, Color::Reset);
            footer = "[Esc] Inventory".into()
        } else if let Some(reason) = &self.failure {
            lines(&mut content, "Check failed", Color::LightRed);
            lines(&mut content, reason, Color::Reset);
            footer = "[r] Retry   [q] Quit".into();
        } else if let Some(c) = &self.checked {
            if self.tab == Tab::Chat {
                let status = if self.checking.is_some() {
                    "Checking…"
                } else if c.unsaved {
                    "Unsaved preview"
                } else if c.result.solved() {
                    "✓ Completed"
                } else if c.result.completed_with_warnings {
                    "Warnings · not completed"
                } else {
                    ""
                };
                heading = format!("{status}  {}", title(&label(&c.file)))
                    .trim()
                    .into();
                content = chat(c);
                footer = if c.unsaved {
                    "Save to finish · [?] Help"
                } else if c.result.solved() {
                    "[n] Next   [3] Map   [q] Quit"
                } else {
                    "[h] Hint   [?] Help   [q] Quit"
                }
                .into();
            } else {
                let choices = self.choices(ws, c);
                self.selected = self.selected.min(choices.len().saturating_sub(1));
                if self.tab == Tab::Inventory {
                    let count = choices.len();
                    let noun = if count == 1 { "item" } else { "items" };
                    heading = format!("{} · {count} {noun}", ws.manifest.game);
                    footer = if self.search {
                        format!("/ {}▏", self.filter)
                    } else {
                        format!("[/] Search {}  [Enter] Docs", self.filter)
                    }
                } else {
                    heading = self
                        .world
                        .clone()
                        .unwrap_or_else(|| "WORLD MAP · ◇ open  ○ locked".into());
                    footer = "[Enter] Open   [Esc] Back".into()
                }
                for (i, item) in choices.into_iter().enumerate() {
                    let active = i == self.selected;
                    let text = Line::styled(
                        format!("{} {}", if active { "›" } else { " " }, clean(&item)),
                        if active {
                            Style::new().bold().light_blue()
                        } else {
                            Style::new()
                        },
                    );
                    let height = Paragraph::new(text.clone())
                        .wrap(wrap)
                        .line_count(body.width);
                    if active {
                        pick = Some((targets.len(), height));
                    }
                    targets.extend(std::iter::repeat_n(Some(i), height));
                    content.push(text)
                }
                if content.is_empty() {
                    lines(&mut content, "No available items match.", Color::DarkGray)
                }
            }
        } else {
            let elapsed = self.checking.map_or(0, |t| t.elapsed().as_secs());
            lines(
                &mut content,
                &format!("Checking… {elapsed}s"),
                Color::Yellow,
            );
            lines(&mut content, &ws.manifest.server, Color::DarkGray);
        }
        let paragraph = Paragraph::new(content).wrap(wrap);
        let height = body.height as usize;
        if let Some((start, len)) = pick {
            self.scroll = self
                .scroll
                .min(start)
                .max((start + len.min(height)).saturating_sub(height))
        }
        self.scroll = self
            .scroll
            .min(paragraph.line_count(body.width).saturating_sub(height))
            .min(u16::MAX as usize);
        self.hits = targets.into_iter().skip(self.scroll).take(height).collect();
        f.render_widget(
            Line::styled(clean(&heading), Style::new().cyan().bold()),
            head,
        );
        f.render_widget(paragraph.scroll((self.scroll as u16, 0)), body);
        let footer = if self.error.is_empty() {
            Line::styled(clean(&footer), Color::Gray)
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
                    Key::Char('1') => "chat",
                    Key::Char('2') => "inventory",
                    Key::Char('3') => "map",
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
                    Some(Tab::Chat) => "chat",
                    Some(Tab::Inventory) => "inventory",
                    Some(Tab::Map) => "map",
                    _ => "",
                },
                Mouse::Down(MouseButton::Left) if e.row >= 2 => {
                    if let Some(Some(i)) = self.hits.get(e.row as usize - 2) {
                        self.selected = *i;
                        "select"
                    } else {
                        ""
                    }
                }
                _ => "",
            },
            _ => "",
        }
    }
    async fn action(&mut self, cmd: &str, ws: &Workspace, client: &mut Client) -> Result<()> {
        self.error.clear();
        match cmd {
            "chat" => self.switch(Tab::Chat),
            "inventory" => self.switch(Tab::Inventory),
            "map" => self.switch(Tab::Map),
            "cycle" => self.switch(match self.tab {
                Tab::Chat => Tab::Inventory,
                Tab::Inventory => Tab::Map,
                Tab::Map => Tab::Chat,
            }),
            "help" => {
                self.help = !self.help;
                self.scroll = 0
            }
            "search" if self.listing() && self.tab == Tab::Inventory => self.search = true,
            "back" => {
                self.scroll = 0;
                if self.help {
                    self.help = false
                } else if self.detail.take().is_none() {
                    if self.world.take().is_some() {
                        self.selected = 0
                    } else if self.tab == Tab::Inventory && !self.filter.is_empty() {
                        self.filter.clear();
                        self.selected = 0
                    } else {
                        self.switch(Tab::Chat)
                    }
                }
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
            "left" | "right" if self.tab == Tab::Map && self.world.is_none() => {
                let worlds = worlds(ws);
                if let Some(from) = worlds.get(self.selected) {
                    for (a, b) in &ws.manifest.edges {
                        let (a, b) = if cmd == "right" { (a, b) } else { (b, a) };
                        if a == from
                            && let Some(i) = worlds.iter().position(|w| *w == b)
                        {
                            self.selected = i;
                            break;
                        }
                    }
                }
            }
            "hint" | "retry" => client.send(json!({cmd:true})).await?,
            "next" | "previous" => {
                let c = self.checked.as_ref().context("Waiting for Lean")?;
                match neighbor(ws, c, cmd == "next") {
                    Ok(f) => {
                        client.send(json!({"focus":f.path})).await?;
                        self.switch(Tab::Chat)
                    }
                    Err(e) => {
                        if cmd == "next" {
                            self.switch(Tab::Map)
                        }
                        return Err(e);
                    }
                }
            }
            "select" if self.listing() => {
                let c = self.checked.as_ref().context("Waiting for Lean")?;
                if self.tab == Tab::Inventory {
                    let (k, t) = *items(c, &self.filter)
                        .get(self.selected)
                        .context("No item")?;
                    let name = t["name"].as_str().unwrap();
                    let content =
                        tokio::time::timeout(Duration::from_secs(2), documentation(ws, k, name))
                            .await??;
                    self.detail = Some(format!("{name}\n\n{content}"));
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
                    self.switch(Tab::Chat);
                } else {
                    self.world = worlds(ws).get(self.selected).map(|v| v.to_string());
                    self.selected = 0;
                    self.scroll = 0;
                }
            }
            _ => {}
        }
        Ok(())
    }
    fn receive(&mut self, msg: Value) -> Result<()> {
        if let Some(e) = msg["error"].as_str() {
            if msg["path"].is_string() || self.checked.is_none() {
                self.failure = Some(e.into());
                self.checked = None;
                self.checking = None;
                self.error.clear();
            } else {
                self.error = e.into();
            }
            return Ok(());
        }
        self.error.clear();
        self.failure = None;
        self.checking = msg["checked"].is_null().then(Instant::now);
        if self
            .checked
            .as_ref()
            .is_some_and(|c| msg["path"] != c.file.path)
        {
            self.checked = None;
            self.switch(Tab::Chat);
        }
        if self.checking.is_none() {
            self.checked = Some(serde_json::from_value(msg["checked"].clone())?);
            if self.tab == Tab::Chat {
                self.scroll = 0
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
    loop {
        term.draw(|f| state.draw(f, ws))?;
        let command = tokio::select! {
            _=tokio::time::sleep(Duration::from_secs(1)), if state.checking.is_some() && state.checked.is_none()=>continue,
            e=events.recv()=>state.input(e.context("Terminal closed")?).to_string(),
            e=client.events.recv()=>{let msg=e.context("Coordinator closed")?;
                if msg["refresh"] == true { *ws=ws.reload()?;state=Dock::default();continue; }
                if let Some(cmd)=msg["command"].as_str(){cmd.to_owned()}else{state.receive(msg)?;continue}}
        };
        if command == "quit" {
            break;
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
        let mut terminal = Terminal::new(TestBackend::new(w, h)).unwrap();
        terminal.draw(|f| d.draw(f, ws)).unwrap();
        terminal
            .backend()
            .buffer()
            .content
            .iter()
            .map(|v| v.symbol())
            .collect()
    }
    #[test]
    fn failed_check_replaces_spinner_until_retry() {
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
        let retry = render(&ws, &mut dock, 40, 9);
        assert!(retry.contains("Checking") && !retry.contains("unavailable"));
    }
    #[test]
    fn narrow_panels_and_wrapped_hits() {
        let (ws, mut dock) = fixture();
        let chat = render(&ws, &mut dock, 26, 9);
        assert!(chat.contains("⊢ x = 𝕏") && chat.contains("try rw") && !chat.contains("secret"));
        assert!(render(&ws, &mut dock, 8, 2).contains("Resize"));
        dock.switch(Tab::Inventory);
        let inv = render(&ws, &mut dock, 23, 10);
        assert!(inv.contains("1 item "));
        assert!(inv.contains("rw") && !inv.contains("secret") && inv.contains("Search"));
        assert_eq!(dock.hits[..2], [Some(0), Some(0)]);
        dock.filter = "x".into();
        let empty = render(&ws, &mut dock, 35, 10);
        assert!(empty.contains("0 items") && empty.contains("No available"));
        dock.switch(Tab::Map);
        assert!(render(&ws, &mut dock, 30, 9).contains("◉ W  0/1"));
    }
}
