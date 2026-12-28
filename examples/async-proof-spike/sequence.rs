use vetch_async_host::Receiver;

pub async fn sequence(first: Receiver, second: Receiver) -> u32 {
    let saved = first.await;
    let next = second.await;
    saved.wrapping_add(next)
}
