use vetch_async_host::Receiver;

pub async fn controlled(receiver: Receiver) -> u32 {
    receiver.await.wrapping_add(1)
}
