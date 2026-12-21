pub fn sync_add(x: u32) -> u32 {
    x.wrapping_add(1)
}
pub async fn awaiting(x: u32) -> u32 {
    std::future::ready(x).await.wrapping_add(1)
}
