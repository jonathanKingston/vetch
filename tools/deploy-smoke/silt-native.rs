// SPDX-License-Identifier: AGPL-3.0-or-later
//! In-memory host for the unchanged Silt controller and scene.
use std::cell::RefCell;

#[derive(Default)]
struct State {
    x: f64,
    y: f64,
    heading: f64,
    mask: u32,
    repaired: u32,
    done: bool,
    status: String,
    map: bool,
    engaged: bool,
    fills: usize,
}
thread_local! { static STATE: RefCell<State> = RefCell::new(State::default()); }

pub fn play() {
    crate::mount();
    for input in std::env::args().nth(1).unwrap().chars() {
        if input != '-' {
            crate::control(input.to_digit(10).unwrap());
        }
        STATE.with_borrow_mut(|s| {
            println!(
                "{} {} {} {} {} {} {} {} {} {}",
                s.x,
                s.y,
                s.heading,
                s.mask,
                s.repaired,
                s.done,
                s.map,
                s.engaged,
                s.fills,
                s.status
            );
            s.fills = 0;
        });
    }
}
pub fn create_state() -> u32 {
    STATE.set(State {
        x: 3.5,
        y: 4.35,
        heading: -1.9,
        ..State::default()
    });
    1
}
macro_rules! accessors {
    ($get:ident, $set:ident, $field:ident, $ty:ty) => {
        pub fn $get(_: u32) -> $ty {
            STATE.with_borrow(|s| s.$field)
        }
        pub fn $set(_: u32, value: $ty) {
            STATE.with_borrow_mut(|s| s.$field = value)
        }
    };
}
accessors!(player_x, set_x, x, f64);
accessors!(player_y, set_y, y, f64);
accessors!(heading, set_heading, heading, f64);
accessors!(relay_mask, set_mask, mask, u32);
accessors!(repaired_mask, set_repaired, repaired, u32);
accessors!(is_done, set_done, done, bool);
pub fn map_open() -> bool {
    STATE.with_borrow(|s| s.map)
}
pub fn set_map(v: &str) {
    STATE.with_borrow_mut(|s| s.map = v.parse().unwrap())
}
pub fn spanner(v: &str) {
    STATE.with_borrow_mut(|s| s.engaged = v == "engaged")
}
pub fn message(v: &str) {
    STATE.with_borrow_mut(|s| s.status = v.into())
}
pub fn fill(_: u32, _: f64, _: f64, _: f64, _: f64) {
    STATE.with_borrow_mut(|s| s.fills += 1)
}
pub fn context() -> u32 {
    1
}
pub fn current_state() -> u32 {
    1
}
pub fn store_state(_: u32) {}
pub fn is_key(_: u32, _: &str) -> bool {
    false
}
pub fn prevent(_: u32) {}
pub fn listen_button(_: &str, _: u32) -> u32 {
    1
}
pub fn listen_keys() -> u32 {
    1
}
pub fn color(_: u32, _: &str) {}
pub fn gradient(_: u32, _: u32) {}
pub fn linear(_: u32, _: f64, _: f64, _: f64, _: f64) -> u32 {
    1
}
pub fn radial(_: u32, _: f64, _: f64, _: f64, _: f64, _: f64, _: f64) -> u32 {
    1
}
pub fn release(_: u32) {}
pub fn stop(_: u32, _: f64, _: &str) {}
