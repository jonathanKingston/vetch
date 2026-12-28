use std::{
    future::Future,
    pin::Pin,
    task::{Context, Poll},
};
pub struct WakeOnce {
    polled: bool,
    value: u32,
}
impl Future for WakeOnce {
    type Output = u32;
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<u32> {
        if self.polled {
            return Poll::Ready(self.value);
        }
        self.polled = true;
        cx.waker().wake_by_ref();
        Poll::Pending
    }
}
pub async fn with_wake(value: u32) -> u32 {
    let f = WakeOnce {
        polled: false,
        value,
    };
    f.await.wrapping_add(1)
}
