//! LSP stdio framing shared by the editor endpoint and Lean client.
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use tokio::io::{AsyncBufRead, AsyncBufReadExt, AsyncReadExt, AsyncWrite, AsyncWriteExt};
const MAX_BODY: usize = 32 * 1024 * 1024;
pub async fn read(input: &mut (impl AsyncBufRead + Unpin)) -> Result<Value> {
    let mut length = None;
    let mut headers = input.take(8192);
    loop {
        let mut line = String::new();
        headers.read_line(&mut line).await?;
        ensure!(line.ends_with('\n'), "Missing or oversized LSP header");
        if line.trim().is_empty() {
            break;
        }
        let (key, val) = line.split_once(':').context("Invalid LSP header")?;
        if key.eq_ignore_ascii_case("content-length") {
            ensure!(length.is_none(), "Duplicate length");
            length = Some(val.trim().parse::<usize>()?);
        }
    }
    let len = length.context("Missing length")?;
    ensure!(len <= MAX_BODY, "LSP body too large");
    let mut bytes = vec![0; len];
    input.read_exact(&mut bytes).await?;
    Ok(serde_json::from_slice(&bytes)?)
}
pub async fn write(out: &mut (impl AsyncWrite + Unpin), msg: &Value) -> Result<()> {
    let bytes = serde_json::to_vec(msg)?;
    out.write_all(format!("Content-Length: {}\r\n\r\n", bytes.len()).as_bytes())
        .await?;
    out.write_all(&bytes).await?;
    out.flush().await?;
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    #[tokio::test]
    async fn framing() -> Result<()> {
        let mut bytes = vec![];
        let msg = serde_json::json!({"text":"⊢ 𝕏"});
        write(&mut bytes, &msg).await?;
        write(&mut bytes, &msg).await?;
        let mut input = bytes.as_slice();
        assert_eq!(read(&mut input).await?, msg);
        assert_eq!(read(&mut input).await?, msg);
        for data in [
            "Content-Length: 90000000\r\n\r\n",
            "Content-Length: 3\r\n\r\n{}",
            "Content-Length: 2\nContent-Length: 2\n\n{}",
        ] {
            assert!(read(&mut data.as_bytes()).await.is_err())
        }
        Ok(())
    }
}
