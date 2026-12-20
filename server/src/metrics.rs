//! Aggregate counters only. Neither session IDs nor proof text enter the labels.
use crate::Code;
use axum::{Router, http::header, routing::get};
use serde_json::Value;
use std::{fmt::Write, sync::Mutex, time::Instant};
use tokio::net::TcpListener;

const BOUNDS: [f64; 9] = [0.1, 0.5, 1., 2., 5., 10., 30., 60., 120.];
const LABELS: [&str; 6] = [
    "completed",
    "warnings",
    "incomplete",
    "superseded",
    "timeout",
    "error",
];
#[derive(Default)]
struct Stats {
    active: u64,
    total: [u64; LABELS.len()],
    buckets: [u64; BOUNDS.len()],
    seconds: f64,
}
static STATS: Mutex<Stats> = Mutex::new(Stats {
    active: 0,
    total: [0; 6],
    buckets: [0; 9],
    seconds: 0.,
});
// Include queue time. A dropped HTTP future is an error, never a leaked gauge.
pub struct Timer {
    start: Instant,
    outcome: usize,
}
impl Timer {
    pub fn begin() -> Self {
        STATS.lock().unwrap().active += 1;
        Self {
            start: Instant::now(),
            outcome: 5,
        }
    }
    pub fn finish(&mut self, result: &crate::Api<Value>) {
        self.outcome = match result {
            Ok(v) if v["completed"] == true => 0,
            Ok(v) if v["completedWithWarnings"] == true => 1,
            Ok(_) => 2,
            Err(e) if e.0 == Code::CONFLICT => 3,
            Err(e) if e.0 == Code::GATEWAY_TIMEOUT => 4,
            Err(_) => 5,
        }
    }
}
impl Drop for Timer {
    fn drop(&mut self) {
        let mut s = STATS.lock().unwrap();
        s.active -= 1;
        s.total[self.outcome] += 1;
        let d = self.start.elapsed().as_secs_f64();
        s.seconds += d;
        for (count, bound) in s.buckets.iter_mut().zip(BOUNDS) {
            if d <= bound {
                *count += 1
            }
        }
    }
}
fn report() -> String {
    let s = STATS.lock().unwrap();
    let mut out = format!(
        "# TYPE lean4game_checks_active gauge\nlean4game_checks_active {}\n# TYPE lean4game_checks_total counter\n",
        s.active
    );
    for (label, n) in LABELS.iter().zip(s.total) {
        writeln!(out, "lean4game_checks_total{{result=\"{label}\"}} {n}").unwrap();
    }
    let key = "lean4game_check_duration_seconds";
    writeln!(out, "# TYPE {key} histogram").unwrap();
    for (b, n) in BOUNDS.iter().zip(s.buckets) {
        writeln!(out, "{key}_bucket{{le=\"{b}\"}} {n}").unwrap();
    }
    let count = s.total.iter().sum::<u64>();
    writeln!(
        out,
        "{key}_bucket{{le=\"+Inf\"}} {count}\n{key}_sum {}\n{key}_count {count}",
        s.seconds
    )
    .unwrap();
    out
}
pub async fn listen() -> std::io::Result<()> {
    let socket = TcpListener::bind("0.0.0.0:9091").await?;
    tokio::spawn(async move {
        let routes = Router::new().route(
            "/metrics",
            get(|| async {
                (
                    [(
                        header::CONTENT_TYPE,
                        "text/plain; version=0.0.4; charset=utf-8",
                    )],
                    report(),
                )
            }),
        );
        if let Err(e) = axum::serve(socket, routes).await {
            eprintln!("Metrics listener stopped: {e}")
        }
    });
    Ok(())
}
