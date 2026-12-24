//! A registry entry is only a mailbox. Its owner exclusively drives and reaps Lean.
use crate::{Api, App, Code, Failure, internal, lean::Lean};
use anyhow::{Result, ensure};
use axum::{
    Json,
    extract::{Path, State, rejection::JsonRejection},
};
use lean4game_core::Check;
use serde_json::{Value, json};
use std::{
    collections::HashMap,
    env,
    sync::{Arc, Mutex},
    time::Duration,
};
use tokio::{
    sync::{Notify, Semaphore, oneshot},
    time::{Instant, sleep_until, timeout_at},
};

const GONE: Failure = Failure(Code::NOT_FOUND);
const TIMEOUT: Failure = Failure(Code::GATEWAY_TIMEOUT);
struct Job {
    check: Check,
    deadline: Instant,
    reply: oneshot::Sender<Api<Value>>,
}
#[derive(Default)]
struct Mailbox {
    pending: Option<Job>,
    retired: Arc<Notify>,
    wake: Arc<Notify>,
    stop: Arc<Notify>,
}
impl Mailbox {
    fn put(&mut self, job: Job) {
        if let Some(old) = self.pending.replace(job) {
            let _ = old.reply.send(Err(Failure(Code::CONFLICT)));
        }
        self.wake.notify_one()
    }
}
impl Drop for Mailbox {
    fn drop(&mut self) {
        self.stop.notify_one();
        if let Some(old) = self.pending.take() {
            let _ = old.reply.send(Err(GONE));
        }
    }
}
pub struct Sessions {
    slots: Mutex<HashMap<String, Mailbox>>,
    capacity: Arc<Semaphore>,
    idle: Duration,
    limit: Duration,
}
fn setting(name: &str, default: u64) -> Result<u64> {
    let v = match env::var(name) {
        Ok(s) => s.parse()?,
        Err(_) => default,
    };
    ensure!((1..=86_400_000).contains(&v), "Invalid {name}");
    Ok(v)
}
impl Sessions {
    pub fn new() -> Result<Self> {
        Ok(Self {
            slots: Mutex::default(),
            capacity: Arc::new(Semaphore::new(setting("LEAN_MAX_SESSIONS", 2)? as usize)),
            idle: Duration::from_secs(setting("LEAN_IDLE_MINUTES", 5)? * 60),
            limit: Duration::from_millis(setting("LEAN_CHECK_TIMEOUT_MS", 120_000)?),
        })
    }
    fn remove(&self, id: &str) -> Api<Arc<Notify>> {
        let entry = self.slots.lock().unwrap().remove(id).ok_or(GONE)?;
        Ok(entry.retired.clone())
    }
    async fn serve(&self, id: &str, lean: &mut Lean, wake: Arc<Notify>) -> Result<()> {
        timeout_at(Instant::now() + self.limit, lean.initialize()).await??;
        loop {
            tokio::select! {
                biased;
                _ = wake.notified() => {},
                _ = sleep_until(Instant::now() + self.idle) => break,
            }
            let next = self
                .slots
                .lock()
                .unwrap()
                .get_mut(id)
                .and_then(|s| s.pending.take());
            let Some(mut job) = next else { continue };
            if job.reply.is_closed() {
                continue;
            }
            if job.deadline <= Instant::now() {
                let _ = job.reply.send(Err(TIMEOUT));
                continue;
            }
            match timeout_at(job.deadline, lean.check(&job.check, &mut job.reply)).await {
                Ok(Ok(None)) => continue,
                Ok(Ok(Some(value))) => {
                    let _ = job.reply.send(Ok(value));
                }
                Ok(Err(e)) => {
                    let _ = job.reply.send(Err(internal(e)));
                    break;
                }
                Err(_) => {
                    let _ = job.reply.send(Err(TIMEOUT));
                    break;
                }
            }
        }
        Ok(())
    }
}

pub async fn start(
    State(app): State<Arc<App>>,
    Path(game): Path<String>,
) -> Api<(Code, Json<Value>)> {
    let path = app.catalog.game(&game).await.ok_or(GONE)?;
    let permit = app
        .sessions
        .capacity
        .clone()
        .try_acquire_owned()
        .map_err(|_| Failure(Code::SERVICE_UNAVAILABLE))?;
    let (mut child, mut lean) = Lean::spawn(path).await.map_err(internal)?;
    let id = uuid::Uuid::new_v4().to_string();
    let entry = Mailbox::default();
    let wake = entry.wake.clone();
    let stop = entry.stop.clone();
    let retired = entry.retired.clone();
    app.sessions.slots.lock().unwrap().insert(id.clone(), entry);
    let response = json!({"id":id,"status":"starting"});
    tokio::spawn(async move {
        tokio::select! {
            biased;
            _ = stop.notified() => {},
            _ = child.wait() => {},
            ready = app.sessions.serve(&id, &mut lean, wake) => {
                if let Err(e) = ready { eprintln!("Lean startup failed: {e}") }
            }
        }
        let _ = app.sessions.remove(&id);
        if let Some(pid) = child.id() {
            // SAFETY: spawn created a dedicated pgid. The child has not been reaped,
            // so this group cannot have been assigned to a different process.
            unsafe {
                libc::killpg(pid as i32, libc::SIGKILL);
            }
            let _ = child.kill().await;
        }
        drop(permit);
        retired.notify_one();
    });
    Ok((Code::CREATED, Json(response)))
}
pub async fn stop(State(app): State<Arc<App>>, Path(id): Path<String>) -> Api<Json<Value>> {
    app.sessions.remove(&id)?.notified().await;
    Ok(Json(json!({"id":id,"status":"exited"})))
}
pub async fn touch(State(app): State<Arc<App>>, Path(id): Path<String>) -> Api<Code> {
    app.sessions
        .slots
        .lock()
        .unwrap()
        .get(&id)
        .ok_or(GONE)?
        .wake
        .notify_one();
    Ok(Code::NO_CONTENT)
}
pub async fn check(
    State(app): State<Arc<App>>,
    Path(id): Path<String>,
    input: Result<Json<Check>, JsonRejection>,
) -> Api<Json<Value>> {
    let Json(check) = input.map_err(|e| {
        Failure(if e.status() == Code::UNPROCESSABLE_ENTITY {
            Code::BAD_REQUEST
        } else {
            e.status()
        })
    })?;
    if !check.valid() {
        return Err(Failure(Code::BAD_REQUEST));
    }
    let deadline = Instant::now() + app.sessions.limit;
    let (reply, rx) = oneshot::channel();
    app.sessions
        .slots
        .lock()
        .unwrap()
        .get_mut(&id)
        .ok_or(GONE)?
        .put(Job {
            check,
            reply,
            deadline,
        });
    let mut timer = crate::metrics::Timer::begin();
    let result = match timeout_at(deadline, rx).await {
        Err(_) => Err(TIMEOUT),
        Ok(Err(_)) => Err(GONE),
        Ok(Ok(v)) => v,
    };
    timer.finish(&result);
    result.map(Json)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[tokio::test]
    async fn only_latest_waits_and_drop_rejects() {
        let mut m = Mailbox::default();
        let mut submit = || {
            let (reply, rx) = oneshot::channel();
            m.put(Job {
                check: Check {
                    world: "A".into(),
                    level: 1,
                    difficulty: 2,
                    inventory: vec![],
                    tactics: vec![],
                    hovers: false,
                    trace: false,
                },
                deadline: Instant::now(),
                reply,
            });
            rx
        };
        let a = submit();
        let b = submit();
        assert_eq!(a.await.unwrap().unwrap_err().0, Code::CONFLICT);
        let stop = m.stop.clone();
        drop(m);
        stop.notified().await;
        assert_eq!(b.await.unwrap().unwrap_err().0, Code::NOT_FOUND)
    }
}
