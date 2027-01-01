// SPDX-License-Identifier: AGPL-3.0-or-later
#![deny(unsafe_code)]
mod imports;
mod scene;
use imports::*;

const WIDTH: f64 = 640.0;
const HEIGHT: f64 = 400.0;

fn paint(state: u32) {
    scene::draw(
        WIDTH,
        HEIGHT,
        player_x(state),
        player_y(state),
        heading(state),
        0.47,
        relay_mask(state),
    );
    if map_open() {
        scene::chart(state);
    }
}

pub fn mount() {
    let state = create_state();
    store_state(state);
    let _ = listen_keys();
    let _ = listen_button("#forward", 0);
    let _ = listen_button("#back", 1);
    let _ = listen_button("#left", 2);
    let _ = listen_button("#right", 3);
    let _ = listen_button("#tune", 4);
    let _ = listen_button("#restart", 5);
    let _ = listen_button("#repair", 6);
    let _ = listen_button("#map-toggle", 7);
    paint(state);
    message("Tune the three stations, then take the lift.");
}

pub fn keyboard(event: u32) {
    if is_key(event, "arrowup") || is_key(event, "w") {
        prevent(event);
        control(0);
    } else if is_key(event, "arrowdown") || is_key(event, "s") {
        prevent(event);
        control(1);
    } else if is_key(event, "arrowleft") || is_key(event, "a") {
        prevent(event);
        control(2);
    } else if is_key(event, "arrowright") || is_key(event, "d") {
        prevent(event);
        control(3);
    } else if is_key(event, "e") {
        prevent(event);
        control(4);
    } else if is_key(event, "f") {
        prevent(event);
        control(6);
    } else if is_key(event, "m") {
        prevent(event);
        control(7);
    }
}

fn walkable(x: f64, y: f64) -> bool {
    if x < 0.15 || y < 0.15 || x > 16.85 || y > 14.85 {
        return false;
    }
    tile((x - 0.15) as i32, (y - 0.15) as i32) != 35
        && tile((x + 0.15) as i32, (y - 0.15) as i32) != 35
        && tile((x - 0.15) as i32, (y + 0.15) as i32) != 35
        && tile((x + 0.15) as i32, (y + 0.15) as i32) != 35
}

fn near(x: f64, y: f64, ox: f64, oy: f64) -> bool {
    let dx = x - ox;
    let dy = y - oy;
    dx * dx + dy * dy < 1.17
}
pub fn control(action: u32) {
    let s = current_state();
    if action == 7 {
        set_map(if map_open() { "false" } else { "true" });
        paint(s);
        return;
    }
    spanner("");
    if action == 5 {
        set_map("false");
        set_x(s, 3.5);
        set_y(s, 4.35);
        set_heading(s, -1.9);
        set_mask(s, 0);
        set_repaired(s, 0);
        set_done(s, false);
        message("Tune the three stations, then take the lift.");
    } else if is_done(s) {
        return;
    } else if action == 0 || action == 1 {
        let distance = if action == 0 { 0.22 } else { -0.22 };
        let x = player_x(s);
        let y = player_y(s);
        let next_x = x + cosine(heading(s)) * distance;
        let next_y = y + sine(heading(s)) * distance;
        if walkable(next_x, y) {
            set_x(s, next_x);
        }
        if walkable(player_x(s), next_y) {
            set_y(s, next_y);
        }
    } else if action == 2 || action == 3 {
        let delta = if action == 2 { -0.18 } else { 0.18 };
        set_heading(s, wrap_angle(heading(s) + delta));
    } else if action == 4 || action == 6 {
        let x = player_x(s);
        let y = player_y(s);
        let mask = relay_mask(s);
        if near(x, y, 2.5, 2.5) {
            station(s, action, 1, "North intake tuned.");
        } else if near(x, y, 6.5, 8.5) {
            station(s, action, 2, "Central intake tuned.");
        } else if near(x, y, 14.5, 10.5) {
            station(s, action, 4, "East intake tuned.");
        } else if action == 4 && near(x, y, 15.5, 2.5) {
            if mask == 7 {
                set_done(s, true);
                message("Lift secured. You escaped Silt Relay.");
            } else {
                message("The lift needs all three stations.");
            }
        } else {
            message("Move closer to a station or the lift.");
        }
    }
    paint(s);
}

fn station(s: u32, action: u32, bit: u32, tuned: &str) {
    let repaired = repaired_mask(s);
    if action == 6 {
        set_repaired(s, repaired | bit);
        spanner("engaged");
        message("Station repaired. Use it to tune the relay.");
    } else if repaired & bit == 0 {
        message("Repair the station first.");
    } else {
        set_mask(s, relay_mask(s) | bit);
        message(tuned);
    }
}

fn wrap_angle(a: f64) -> f64 {
    if a > 3.141592653589793 {
        a - 6.283185307179586
    } else if a < -3.141592653589793 {
        a + 6.283185307179586
    } else {
        a
    }
}

// Scalar approximation for the JS-first adapted camera, not a compiler
// claim about Rust math intrinsics. Movement and drawing share this function.
fn sine(a: f64) -> f64 {
    let t = wrap_angle(a);
    let x = if t > 1.5707963267948966 {
        3.141592653589793 - t
    } else if t < -1.5707963267948966 {
        -3.141592653589793 - t
    } else {
        t
    };
    let z = x * x;
    x * (1.0
        + z * (-1.0 / 6.0
            + z * (1.0 / 120.0
                + z * (-1.0 / 5040.0 + z * (1.0 / 362880.0 + z * (-1.0 / 39916800.0))))))
}
fn cosine(a: f64) -> f64 {
    sine(a + 1.5707963267948966)
}

fn tile(x: i32, y: i32) -> u32 {
    if x < 0 || y < 0 || x >= 17 || y >= 15 {
        return 35;
    }
    let cell = x + 17 * y;
    match cell {
        0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 23 | 33
        | 34 | 40 | 43 | 44 | 45 | 50 | 51 | 57 | 60 | 62 | 67 | 68 | 77 | 79 | 84 | 85 | 86
        | 87 | 89 | 90 | 91 | 92 | 93 | 94 | 96 | 97 | 98 | 101 | 102 | 110 | 118 | 119 | 122
        | 123 | 124 | 127 | 130 | 131 | 132 | 135 | 136 | 139 | 144 | 147 | 152 | 153 | 156
        | 161 | 164 | 169 | 170 | 173 | 174 | 175 | 178 | 181 | 186 | 187 | 200 | 203 | 204
        | 205 | 206 | 208 | 209 | 210 | 211 | 212 | 213 | 217 | 220 | 221 | 234 | 237 | 238
        | 239 | 240 | 241 | 242 | 243 | 244 | 245 | 246 | 247 | 248 | 249 | 250 | 251 | 252
        | 253 | 254 => 35,
        36 => 97,
        142 => 98,
        184 => 99,
        49 => 69,
        _ => 46,
    }
}
