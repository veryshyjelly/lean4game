//! One workspace, one player. A private socket lives only as long as the last UI.
use crate::{
    api::Api,
    player::{Checked, Player},
    workspace::{Workspace, atomic},
};
use anyhow::{Context, Result, ensure};
use lean4game_core::lsp;
use serde_json::{Value, json};
use std::{
    collections::HashMap,
    fs,
    os::unix::fs::{FileTypeExt, MetadataExt},
    path::Path,
    process::Stdio,
    sync::Arc,
    time::Duration,
};
use tokio::{
    io::AsyncBufReadExt,
    io::BufReader,
    net::{UnixListener, UnixStream, unix::OwnedWriteHalf},
    sync::{mpsc, watch},
};

pub const COMMANDS: &[&str] = &[
    "chat", // legacy binding
    "goals",
    "guide",
    "pin",
    "outline",
    "inventory",
    "map",
    "games",
    "cycle",
    "next",
    "previous",
    "hint",
    "retry",
    "up",
    "down",
    "left",
    "right",
    "select",
    "back",
    "help",
];
pub struct Client {
    out: OwnedWriteHalf,
    game: Option<String>,
    pub cursor_support: bool,
    pub events: mpsc::Receiver<Value>,
}
impl Client {
    // The last client waits for the server slot to be released. Other clients
    // can exit immediately, regardless of who started the helper.
    pub async fn detach(mut self) -> Result<()> {
        self.send(json!({"detach":true})).await?;
        while let Some(event) = self.events.recv().await {
            if event["detached"] == true {
                return Ok(());
            }
        }
        anyhow::bail!("Workspace closed before detaching")
    }
    pub fn changed(&mut self, ws: &mut Workspace, id: &str) -> Result<()> {
        *ws = ws.sibling(id)?;
        self.game = Some(id.to_owned());
        Ok(())
    }
    pub async fn send(&mut self, mut value: Value) -> Result<()> {
        // A delayed edit could have exactly the same relative path and version
        // as a proof in another game. Scope requests to the sender's selection.
        if let Some(game) = &self.game {
            value["game"] = json!(game);
        }
        lsp::write(&mut self.out, &value).await
    }
}
pub fn check_trust(dir: &Path) -> Result<()> {
    let meta = dir.symlink_metadata()?;
    ensure!(
        meta.is_dir() && meta.mode() & 0o022 == 0,
        "Unsafe trust directory"
    );
    let private = dir.join("ipc");
    ensure!(
        !crate::workspace::exists(&private, true)? || private.metadata()?.mode() & 0o077 == 0,
        "Private socket directory required"
    );
    Ok(())
}
fn socket_path(ws: &Workspace) -> Result<std::path::PathBuf> {
    let dir = ws.pin.parent().unwrap();
    check_trust(dir)?;
    let hash = ws.pin.file_stem().unwrap().to_str().unwrap();
    Ok(dir.join("ipc").join(format!("{}.sock", &hash[..32])))
}
fn socket(ws: &Workspace) -> Result<std::path::PathBuf> {
    let path = socket_path(ws)?;
    crate::workspace::mkdir(path.parent().unwrap())?;
    Ok(path)
}
// Doctor must not create an IPC directory, start a worker or attach either UI.
pub async fn attached(ws: &Workspace) -> Result<(bool, bool)> {
    let stream = match UnixStream::connect(socket_path(ws)?).await {
        Ok(stream) => stream,
        Err(e)
            if matches!(
                e.kind(),
                std::io::ErrorKind::NotFound | std::io::ErrorKind::ConnectionRefused
            ) =>
        {
            return Ok((false, false));
        }
        Err(e) => return Err(e.into()),
    };
    let mut c = connect(stream);
    c.send(json!({"status":true})).await?;
    let status = c.events.recv().await.context("Coordinator closed")?;
    serde_json::from_value(status["attached"].clone())
        .context("Restart the old editor and dock to enable session diagnostics")
}
fn connect(stream: UnixStream) -> Client {
    let (read, out) = stream.into_split();
    let (tx, events) = mpsc::channel(16);
    tokio::spawn(async move {
        let mut input = BufReader::new(read);
        while let Ok(msg) = lsp::read(&mut input).await {
            if tx.send(msg).await.is_err() {
                break;
            }
        }
    });
    Client {
        out,
        events,
        game: None,
        cursor_support: false,
    }
}
// The helper has no terminal handles. Its lock covers binding, the entire
// session, and unlinking. Concurrent launchers wait for a readiness line.
struct Binding {
    listener: UnixListener,
    _lock: fs::File,
    path: std::path::PathBuf,
}
impl Drop for Binding {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}
impl Binding {
    fn bind(ws: &Workspace) -> Result<Option<Self>> {
        let path = socket(ws)?;
        let lock = fs::File::options()
            .create(true)
            .append(true)
            .open(path.with_extension("lock"))?;
        match lock.try_lock() {
            Ok(()) => (),
            Err(std::fs::TryLockError::WouldBlock) => return Ok(None),
            Err(e) => return Err(e.into()),
        }
        if let Ok(stat) = path.symlink_metadata() {
            ensure!(stat.file_type().is_socket(), "Unexpected IPC file");
            fs::remove_file(&path)?;
        }
        Ok(Some(Self {
            listener: UnixListener::bind(&path)?,
            _lock: lock,
            path,
        }))
    }
}
pub async fn host(ws: Workspace) -> Result<()> {
    let Some(binding) = Binding::bind(&ws)? else {
        println!("busy");
        return Ok(());
    };
    println!("ready");
    let result = serve(Arc::new(ws), binding).await;
    if let Some(reply) = result? {
        let _ = reply.send(json!({"detached":true})).await;
        reply.closed().await;
    }
    Ok(())
}
pub async fn attach(ws: &Workspace, role: &str) -> Result<Client> {
    let path = socket(ws)?;
    let stream = match UnixStream::connect(&path).await {
        Ok(c) => c,
        Err(_) => {
            let mut child = tokio::process::Command::new(std::env::current_exe()?)
                .arg("coordinator")
                .arg(&ws.root)
                .process_group(0)
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .spawn()?;
            let mut ready = BufReader::new(child.stdout.take().unwrap()).lines();
            tokio::spawn(async move {
                let _ = child.wait().await;
            });
            let status = ready
                .next_line()
                .await?
                .context("Could not start workspace coordinator")?;
            // Another helper may still be binding its socket.
            if status == "busy" {
                return attach_existing(&path, role, &ws.manifest.game).await;
            }
            ensure!(status == "ready", "Unexpected coordinator response");
            UnixStream::connect(&path).await?
        }
    };
    handshake(stream, role, &ws.manifest.game).await
}
async fn attach_existing(path: &Path, role: &str, game: &str) -> Result<Client> {
    for _ in 0..50 {
        if let Ok(c) = UnixStream::connect(path).await {
            return handshake(c, role, game).await;
        }
        tokio::time::sleep(Duration::from_millis(10)).await;
    }
    anyhow::bail!("Coordinator did not become ready")
}
async fn handshake(stream: UnixStream, role: &str, game: &str) -> Result<Client> {
    let mut client = connect(stream);
    client.game = Some(game.into());
    // A pre-upgrade coordinator can still be serving a different endpoint.
    // Require it to reload the trusted route before it can receive a proof.
    request(&mut client, json!({"refresh":true})).await.context(
        "Cannot refresh the running helper. Quit the old terminal and restart the Lean4Game language server in Zed",
    )?;
    client
        .send(json!({"role":role,"cursorSupport":true}))
        .await?;
    let msg = client.events.recv().await.context("Coordinator closed")?;
    ensure!(msg["ready"] == true, "{role} already connected");
    client.cursor_support = msg["cursorSupport"] == true;
    Ok(client)
}
// Only a trusted open can change the selected server. Never accept a URL over IPC.
pub async fn refresh(ws: &Workspace) -> Result<()> {
    match UnixStream::connect(socket(ws)?).await {
        Ok(stream) => request(&mut connect(stream), json!({"refresh":true})).await,
        Err(e)
            if matches!(
                e.kind(),
                std::io::ErrorKind::NotFound | std::io::ErrorKind::ConnectionRefused
            ) =>
        {
            Ok(())
        }
        Err(e) => Err(e.into()),
    }
}
pub async fn control(ws: &Workspace, msg: Value) -> Result<()> {
    let stream = UnixStream::connect(socket(ws)?)
        .await
        .context("No running workspace")?;
    let mut client = connect(stream);
    client.game = Some(ws.manifest.game.clone());
    request(&mut client, msg).await
}
async fn request(c: &mut Client, msg: Value) -> Result<()> {
    c.send(msg).await?;
    let reply = c.events.recv().await.context("Disconnected")?;
    ensure!(
        reply["ok"] == true,
        "{}",
        reply["error"].as_str().unwrap_or("No terminal")
    );
    Ok(())
}
type Tx = mpsc::Sender<Value>;
struct Request {
    peer: u64,
    reply: Tx,
    msg: Value,
}
async fn peer(peer: u64, stream: UnixStream, tx: mpsc::Sender<Request>) {
    let mut c = connect(stream);
    let (reply, mut recv) = mpsc::channel::<Value>(16);
    loop {
        tokio::select! {
            Some(value)=recv.recv()=>{
                let detached=value["detached"]==true;
                if c.send(value).await.is_err() || detached {break}
            },
            value=c.events.recv()=>{let Some(msg)=value else{break};if tx.send(Request{peer,reply:reply.clone(),msg}).await.is_err(){return}}
        }
    }
    let _ = tx
        .send(Request {
            peer,
            reply,
            msg: Value::Null,
        })
        .await;
}
#[derive(Clone, Default)]
struct Revision {
    path: String,
    text: Option<String>,
    version: Option<i64>,
}
async fn worker(
    ws: Arc<Workspace>,
    mut input: watch::Receiver<Revision>,
    output: mpsc::Sender<(Revision, Result<Checked>)>,
) -> Result<()> {
    let mut player = Player::new(&ws, true)?;
    loop {
        tokio::select! {
            r=input.changed()=>{
                if r.is_err(){break}
                let rev=input.borrow_and_update().clone();
                let f=ws.registered(Path::new(&rev.path))?;
                // Watch independently: consuming a revision here would lose the
                // next check and could let the stale result update progress.
                let mut changes = input.clone();
                let cancel = async {
                    // A save of the same editor buffer can reuse the preview.
                    let _ = changes.wait_for(|next| {
                        next.path != rev.path || next.version != rev.version || next.text != rev.text
                    }).await;
                };
                let result = player.check(&ws, f, rev.text.as_deref(),
                    || matches!(input.has_changed(), Ok(false)), cancel).await;
                if matches!(input.has_changed(),Ok(false)) && output.send((rev,result)).await.is_err(){break}
            },
            _=tokio::time::sleep(Duration::from_secs(45))=>{let _=player.keep_alive().await;}
        }
    }
    player.close().await
}
#[derive(Default)]
struct Room {
    clients: HashMap<String, (u64, Tx)>,
    buffers: HashMap<String, (i64, String)>,
    active: String,
    disk: Option<String>,
    cursor: Option<lean4game_core::Point>,
    follow: bool,
    editor_maps: bool,
    // Late clients must distinguish an unfinished check from a failed one.
    result: Option<Result<Checked>>,
    version: Option<i64>,
}
impl Room {
    fn emit(&self, role: &str, msg: Value) -> Result<()> {
        self.clients
            .get(role)
            .context("Client not connected")?
            .1
            .try_send(msg)
            .context("Client unavailable")
    }
    fn publish(&self, msg: Value) {
        for (_, tx) in self.clients.values() {
            let _ = tx.try_send(msg.clone());
        }
    }
    fn view(&self) -> Value {
        match &self.result {
            Some(Err(e)) => {
                json!({"path":self.active,"version":self.version,"error":e.to_string()})
            }
            result => {
                json!({"path":self.active,"version":self.version,"cursor":self.cursor,"checked":result.as_ref().and_then(|r| r.as_ref().ok())})
            }
        }
    }
    fn select(&mut self, ws: &Workspace, path: String, tx: &watch::Sender<Revision>) -> Result<()> {
        let disk = ws.read(ws.registered(Path::new(&path))?)?;
        let buffer = self.buffers.get(&path);
        let version = buffer.map(|b| b.0);
        if path != self.active || version != self.version {
            self.cursor = None;
        }
        self.version = version;
        self.disk = Some(disk);
        self.active = path.clone();
        self.result = None;
        if self.clients.contains_key("terminal") {
            atomic(&ws.pin.with_extension("sock.last"), &path)?;
        }
        self.publish(self.view());
        tx.send_replace(Revision {
            path,
            text: buffer.map(|b| b.1.clone()),
            version: self.version,
        });
        Ok(())
    }
    async fn request(
        &mut self,
        ws: &Workspace,
        r: &Request,
        tx: &watch::Sender<Revision>,
    ) -> Result<()> {
        let m = &r.msg;
        if let Some(role) = m["role"].as_str() {
            ensure!(
                matches!(role, "terminal" | "editor") && !self.clients.contains_key(role),
                "Already attached"
            );
            self.clients.insert(role.into(), (r.peer, r.reply.clone()));
            if role == "terminal" {
                self.follow = m["cursorSupport"] == true;
            } else {
                self.editor_maps = m["game"] == ws.manifest.game;
            }
            r.reply
                .try_send(json!({"ready":true,"cursorSupport":true}))?;
            if !self.active.is_empty() {
                r.reply.try_send(self.view())?;
                if role == "terminal" {
                    atomic(&ws.pin.with_extension("sock.last"), &self.active)?;
                }
            } else if role == "terminal" {
                self.resume(ws, tx).await?;
            }
            return Ok(());
        }
        // Never apply delayed editor actions to a different buffer or revision.
        let editor = self.clients.get("editor").is_some_and(|c| c.0 == r.peer);
        if editor && (m["hint"] == true || m["focus"].is_string()) {
            ensure!(
                m["path"] == self.active
                    && self.version.is_some()
                    && m["version"].as_i64() == self.version,
                "Proof changed"
            );
        }
        if let Some(cmd) = m["command"].as_str() {
            ensure!(COMMANDS.contains(&cmd), "Unknown dock command");
            self.emit("terminal", m.clone())?;
        } else if let Some(path) = m["focus"].as_str() {
            self.focus(ws, path, tx).await?;
        } else if m["hint"] == true {
            let c = self
                .result
                .as_mut()
                .and_then(|r| r.as_mut().ok())
                .context("No checked proof")?;
            c.progress = ws.update(|p| {
                ensure!(
                    !c.unsaved && ws.read(&c.file)? == c.text,
                    "Save before revealing hints"
                );
                p.reveal(c)
            })?;
            // Both views get the updated hints. Only the requester should
            // scroll the dock or open a hint popup in the editor.
            let mut view = self.view();
            for (peer, tx) in self.clients.values() {
                view["revealed"] = (*peer == r.peer).into();
                let _ = tx.try_send(view.clone());
            }
        } else if m["retry"] == true {
            if self.active.is_empty() {
                self.resume(ws, tx).await?;
            } else {
                self.select(ws, self.active.clone(), tx)?;
            }
        } else {
            ensure!(editor, "Not the editor");
            let path = m["path"].as_str().context("Missing path")?.to_owned();
            if m["activate"] == true {
                if path != self.active
                    && let Some((version, _)) = self.buffers.get(&path)
                    && m["version"] == *version
                {
                    self.select(ws, path, tx)?;
                }
                return Ok(());
            }
            // Cursor messages are local view updates, never selections or edits. Keep the
            // latest point for pending checks and late terminals. Reserve queue room for results.
            if let Some(cursor) = m.get("cursor") {
                if path == self.active
                    && self.version.is_some()
                    && self.version == m["version"].as_i64()
                {
                    let point = serde_json::from_value(cursor.clone())?;
                    if self.cursor != Some(point) {
                        self.cursor = Some(point);
                        if self.follow
                            && self.result.as_ref().is_some_and(Result::is_ok)
                            && let Some((_, terminal)) = self.clients.get("terminal")
                            && terminal.capacity() > 1
                        {
                            let _ = terminal.try_send(m.clone());
                        }
                    }
                }
                return Ok(());
            }
            ws.registered(Path::new(&path))?;
            if let Some(text) = m["text"].as_str() {
                ensure!(text.len() <= 102400, "Proof too large");
                let version = m["version"].as_i64().context("Version required")?;
                self.buffers
                    .insert(path.clone(), (version, text.to_owned()));
            } else if m["close"] == true {
                self.buffers.remove(&path);
                if path != self.active {
                    return Ok(());
                }
            }
            if m["restore"] != true {
                self.select(ws, path, tx)?;
            }
        }
        Ok(())
    }
    async fn resume(&mut self, ws: &Workspace, tx: &watch::Sender<Revision>) -> Result<()> {
        self.focus(ws, &ws.resume_path()?, tx).await
    }
    async fn focus(
        &mut self,
        ws: &Workspace,
        path: &str,
        tx: &watch::Sender<Revision>,
    ) -> Result<()> {
        let f = ws.registered(Path::new(path))?;
        ensure!(
            ws.progress()?.available(&ws.manifest, f) || ws.read(f).is_ok(),
            "Level is locked"
        );
        ws.materialize(f, &Api::new(&ws.manifest.server)?).await?;
        self.select(ws, f.path.clone(), tx)?;
        let _ = self.emit("editor", json!({"show":f.path}));
        Ok(())
    }
}
struct Worker {
    input: watch::Sender<Revision>,
    results: mpsc::Receiver<(Revision, Result<Checked>)>,
    job: tokio::task::JoinHandle<Result<()>>,
}
impl Worker {
    fn start(ws: Arc<Workspace>) -> Self {
        let (input, rx) = watch::channel(Revision::default());
        let (out, results) = mpsc::channel(1);
        let job = tokio::spawn(worker(ws, rx, out));
        Self {
            input,
            results,
            job,
        }
    }
    async fn stop(self) -> Result<()> {
        drop(self.input);
        drop(self.results);
        self.job.await?
    }
}
// Only the attached terminal may request a switch. The destination was opened
// by the picker; validate it again, and reserve its socket before retiring the
// current player. A busy game or a bad pin leaves the old session intact.
fn destination(ws: &Workspace, room: &Room, r: &Request, id: &str) -> Result<(Workspace, Binding)> {
    ensure!(
        room.clients.get("terminal").is_some_and(|c| c.0 == r.peer),
        "Not the dock"
    );
    ensure!(
        !room.clients.contains_key("editor") || room.editor_maps,
        "Restart the editor to switch games"
    );
    ensure!(
        room.clients.values().all(|(_, tx)| tx.capacity() > 2),
        "Session busy; try again"
    );
    let next = ws.sibling(id)?;
    next.read(next.registered(Path::new(&next.resume_path()?))?)?;
    let binding = Binding::bind(&next)?.context("Game already open in another session")?;
    next.remember()?;
    Ok((next, binding))
}
async fn serve(mut ws: Arc<Workspace>, mut binding: Binding) -> Result<Option<Tx>> {
    let (tx, mut messages) = mpsc::channel(32);
    let mut worker = Worker::start(ws.clone());
    let mut count = 0;
    let mut last = None;
    let startup = tokio::time::sleep(Duration::from_secs(5));
    tokio::pin!(startup);
    let mut room = Room::default();
    let mut poll = tokio::time::interval(Duration::from_millis(250));
    loop {
        tokio::select! {
            _=&mut startup, if room.clients.is_empty()=>break,
            incoming=binding.listener.accept()=>{count+=1;tokio::spawn(peer(count,incoming?.0,tx.clone()));},
            Some(r)=messages.recv()=>{
                if r.msg.is_null() || r.msg["detach"]==true {
                    let editor=room.clients.get("editor").is_some_and(|v|v.0==r.peer);
                    room.clients.retain(|_,v|v.0!=r.peer);
                    let ack=(!r.msg.is_null()).then_some(r.reply);
                    if room.clients.is_empty(){last=ack;break}
                    if let Some(reply)=ack {let _=reply.try_send(json!({"detached":true}));}
                    if editor {
                        room.buffers.clear();
                        if room.active.is_empty(){room.resume(&ws, &worker.input).await?;}
                        else {room.select(&ws,room.active.clone(),&worker.input)?;}
                    }
                    continue
                }
                if r.msg["game"].is_string() && r.msg["game"] != ws.manifest.game {
                    if !room.clients.values().any(|c| c.0 == r.peer) {
                        let _=r.reply.try_send(json!({"error":"Game changed"}));
                    }
                    continue;
                }
                if let Some(id) = r.msg["switchGame"].as_str() {
                    let (next, socket) = match destination(&ws, &room, &r, id) {
                        Ok(pair) => pair,
                        Err(e) => { let _ = r.reply.try_send(json!({"error":e.to_string()})); continue; }
                    };
                    // Wait for stop before the first check, even on a one-slot server.
                    let _ = worker.stop().await;
                    binding = socket;
                    ws = Arc::new(next);
                    worker = Worker::start(ws.clone());
                    room = Room { clients: room.clients, follow: room.follow, editor_maps: room.editor_maps, ..Room::default() };
                    room.publish(json!({"gameChanged":id}));
                    // The editor restores any live versions before requesting resume.
                    if !room.clients.contains_key("editor") {room.resume(&ws, &worker.input).await?;}
                    continue;
                }
                if r.msg["status"] == true {
                    let attached = (room.clients.contains_key("editor"), room.clients.contains_key("terminal"));
                    let _ = r.reply.try_send(json!({"attached":attached}));
                    continue;
                }
                if r.msg["refresh"] == true {
                    let next = ws.reload()?;
                    if next.manifest.server != ws.manifest.server {
                        // Dropping the old input invalidates pending saves. A fresh channel
                        // also discards queued results with the same path and LSP version.
                        ws = Arc::new(next);
                        let old = std::mem::replace(&mut worker, Worker::start(ws.clone()));
                        let _ = tokio::time::timeout(Duration::from_secs(1), old.stop()).await;
                        room.result = None;
                        room.publish(json!({"refresh":true}));
                        if !room.active.is_empty() {
                            room.select(&ws,room.active.clone(),&worker.input)?;
                        }
                    }
                    let _ = r.reply.try_send(json!({"ok":true}));
                    continue;
                }
                let answer=room.request(&ws,&r,&worker.input).await;
                if let Err(e)=answer{let _=r.reply.try_send(json!({"error":e.to_string()}));}
                else if !room.clients.values().any(|v|v.0==r.peer){let _=r.reply.try_send(json!({"ok":true}));}
            },
            result=worker.results.recv()=>{
                let Some((rev,result))=result else{break};
                if rev.path!=room.active || rev.version!=room.version {continue}
                room.result = Some(result);
                room.publish(room.view());
            },
            _=poll.tick(),if !room.active.is_empty() && room.version.is_none()=>{
                let f=ws.registered(Path::new(&room.active))?;
                if let Ok(text)=ws.read(f) && room.disk.as_ref()!=Some(&text){room.select(&ws,f.path.clone(),&worker.input)?;}
            }
        }
    }
    worker.stop().await?;
    Ok(last)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[tokio::test]
    async fn late_terminal_receives_failed_check() -> Result<()> {
        let mut room = Room {
            active: "A/01.leangame".into(),
            result: Some(Err(anyhow::anyhow!("Lean unavailable"))),
            ..Default::default()
        };
        let dir = tempfile::tempdir()?;
        let ws = Workspace {
            root: dir.path().into(),
            pin: dir.path().join("pin.json"),
            manifest: serde_json::from_value(
                json!({"version":2,"game":"test","server":"http://localhost","files":[]}),
            )?,
        };
        let (tx, _rx) = watch::channel(Revision::default());
        let (reply, mut events) = mpsc::channel(2);
        let r = Request {
            peer: 1,
            reply,
            msg: json!({"role":"terminal"}),
        };
        room.request(&ws, &r, &tx).await?;
        assert_eq!(events.try_recv()?["ready"], true);
        assert_eq!(events.try_recv()?["error"], "Lean unavailable");
        Ok(())
    }
    #[tokio::test]
    async fn game_switch_requires_a_free_trusted_sibling_on_the_same_server() -> Result<()> {
        let home = tempfile::tempdir()?;
        let trust = home.path().join("pins");
        crate::workspace::mkdir(&trust)?;
        let ws = Workspace {
            root: home.path().join("one"),
            pin: trust.join("first.json"),
            manifest: serde_json::from_value(
                json!({"version":2,"game":"one","server":"http://localhost","files":[]}),
            )?,
        };
        let sibling = home.path().join("two");
        crate::workspace::mkdir(&sibling.join(".lean4game"))?;
        crate::workspace::mkdir(&sibling.join("W"))?;
        fs::write(sibling.join("W/01.leangame"), "")?;
        let data = json!({"version":2,"game":"two","server":"http://localhost",
            "files":[{"world":"W","level":1,"path":"W/01.leangame"}]})
        .to_string();
        let manifest = sibling.join(".lean4game/manifest.json");
        fs::write(&manifest, &data)?;
        let (reply, _rx) = mpsc::channel(8);
        let mut room = Room::default();
        room.clients.insert("terminal".into(), (1, reply.clone()));
        let request = Request {
            peer: 1,
            reply,
            msg: Value::Null,
        };
        assert!(destination(&ws, &room, &request, "two").is_err()); // not pinned
        let root = sibling.canonicalize()?;
        let pin = crate::workspace::pin(&root, &trust)?;
        fs::write(&pin, &data)?;
        let busy = Binding::bind(&ws.sibling("two")?)?.unwrap();
        assert!(destination(&ws, &room, &request, "two").is_err());
        drop(busy);
        let other_server = data.replace("localhost", "elsewhere");
        fs::write(&pin, &other_server)?;
        fs::write(&manifest, &other_server)?;
        assert!(destination(&ws, &room, &request, "two").is_err());
        assert!(Workspace::last_game(home.path(), &trust).is_none());
        fs::write(&pin, &data)?;
        fs::write(&manifest, &data)?;
        let (next, _socket) = destination(&ws, &room, &request, "two")?;
        assert_eq!(next.root, root);
        assert_eq!(Workspace::from_library(home.path(), &trust)?.root, root);
        Ok(())
    }
    #[tokio::test]
    async fn incompatible_helper_is_rejected_before_attach() -> Result<()> {
        let (a, b) = UnixStream::pair()?;
        let mut old = connect(b);
        let server = tokio::spawn(async move {
            assert_eq!(
                old.events.recv().await.unwrap(),
                json!({"refresh":true,"game":"test"})
            );
            old.send(json!({"error":"Not the editor"})).await.unwrap();
            assert!(old.events.recv().await.is_none());
        });
        let err = handshake(a, "terminal", "test").await.err().unwrap();
        assert!(err.to_string().contains("restart"));
        server.await?;
        Ok(())
    }
}
