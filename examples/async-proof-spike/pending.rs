use std::{
    future::Future,
    pin::Pin,
    task::{Context, Poll},
};
pub struct PendingOnce {
    polled: bool,
    value: u32,
}
impl Future for PendingOnce {
    type Output = u32;
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<u32> {
        if self.polled {
            return Poll::Ready(self.value);
        }
        self.polled = true;
        let _ = cx;
        Poll::Pending
    }
}
pub async fn with_pending(value: u32) -> u32 {
    let f = PendingOnce {
        polled: false,
        value,
    };
    f.await.wrapping_add(1)
}
