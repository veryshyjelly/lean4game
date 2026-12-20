mod catalog;
mod lean;
mod metrics;
mod sessions;
use anyhow::Result;
use axum::{
    Json, Router,
    extract::{DefaultBodyLimit, Path, State},
    http::{StatusCode as Code, header},
    response::{IntoResponse, Response},
    routing::{get, post},
};
use catalog::Catalog;
use lean4game_core::valid_world;
use serde_json::json;
use std::{env, io::ErrorKind, sync::Arc};
use tokio::{fs, net::TcpListener};
struct App {
    catalog: Catalog,
    sessions: sessions::Sessions,
}
type Api<T> = Result<T, Failure>;
#[derive(Debug)]
struct Failure(Code);
impl IntoResponse for Failure {
    fn into_response(self) -> Response {
        (
            self.0,
            Json(json!({"error":self.0.canonical_reason().unwrap_or("Server error")})),
        )
            .into_response()
    }
}
fn internal(e: impl std::fmt::Display) -> Failure {
    eprintln!("Server error: {e}");
    Failure(Code::INTERNAL_SERVER_ERROR)
}
async fn list(State(app): State<Arc<App>>) -> Api<Json<Vec<String>>> {
    Ok(Json(app.catalog.list().await.map_err(internal)?))
}
async fn file(app: &App, id: &str, name: String) -> Api<Response> {
    if name.contains(['/', '\\']) || name.contains(char::is_control) {
        return Err(Failure(Code::NOT_FOUND));
    }
    let game = app.catalog.game(id).await.ok_or(Failure(Code::NOT_FOUND))?;
    let bytes = fs::read(game.join(".lake/gamedata").join(name))
        .await
        .map_err(|e| {
            if e.kind() == ErrorKind::NotFound {
                Failure(Code::NOT_FOUND)
            } else {
                internal(e)
            }
        })?;
    Ok(([(header::CONTENT_TYPE, "application/json")], bytes).into_response())
}
async fn game(State(app): State<Arc<App>>, Path(id): Path<String>) -> Api<Response> {
    file(&app, &id, "game.json".into()).await
}
async fn level(
    State(app): State<Arc<App>>,
    Path((id, world, n)): Path<(String, String, u32)>,
) -> Api<Response> {
    if !valid_world(&world) || n == 0 {
        return Err(Failure(Code::NOT_FOUND));
    }
    file(&app, &id, format!("level__{world}__{n}.json")).await
}
async fn doc(
    State(app): State<Arc<App>>,
    Path((id, kind, item)): Path<(String, String, String)>,
) -> Api<Response> {
    let kind = kind.to_ascii_lowercase();
    if !matches!(kind.as_str(), "tactic" | "theorem" | "definition") {
        return Err(Failure(Code::NOT_FOUND));
    }
    file(&app, &id, format!("doc__{kind}__{item}.json")).await
}
#[tokio::main]
async fn main() -> Result<()> {
    let host = env::var("HOST").unwrap_or("0.0.0.0".into());
    let port = env::var("PORT").unwrap_or("8000".into()).parse::<u16>()?;
    if env::var("LEAN4GAME_METRICS").as_deref() == Ok("true") {
        metrics::listen().await?;
    }
    let app = Arc::new(App {
        catalog: Catalog::load().await?,
        sessions: sessions::Sessions::new()?,
    });
    let routes = Router::new()
        .route("/api/games", get(list))
        .route("/api/data/{game}/game", get(game))
        .route("/api/data/{game}/level/{world}/{level}", get(level))
        .route("/api/data/{game}/doc/{kind}/{item}", get(doc))
        .route("/api/lean/start/{game}", post(sessions::start))
        .route("/api/lean/instances/{id}/check", post(sessions::check))
        .route("/api/lean/instances/{id}/keepalive", post(sessions::touch))
        .route("/api/lean/instances/{id}/stop", post(sessions::stop))
        .fallback(|| async { Failure(Code::NOT_FOUND) })
        .layer(DefaultBodyLimit::max(102400))
        .with_state(app);
    let listener = TcpListener::bind((host.as_str(), port)).await?;
    eprintln!("Server listening on {}", listener.local_addr()?);
    axum::serve(listener, routes).await?;
    Ok(())
}
