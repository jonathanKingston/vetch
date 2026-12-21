// SPDX-License-Identifier: AGPL-3.0-or-later
use crate::imports::*;
// These are separate ordered passes. Render floor, walls, cabinets and sprites
// between them; draw the water wash and UI afterwards.
fn ceiling(w: f64, h: f64) {
    let ctx = context();
    let horizon = h * 0.47;
    let sky = linear(ctx, 0.0, 0.0, 0.0, horizon);
    stop(sky, 0.0, "#191b26");
    stop(sky, 0.74, "#34313d");
    stop(sky, 1.0, "#4a3d49");
    gradient(ctx, sky);
    release(sky);
    fill(ctx, 0.0, 0.0, w, horizon);
    color(ctx, "#110e1a70");
    let mut y = 3.0;
    while y < horizon * 0.8 {
        let height = (horizon - y) * 0.025;
        fill(ctx, 0.0, y, w, if height < 1.0 { 1.0 } else { height });
        y += (y + 8.0) * 0.42;
    }
    release(ctx);
}

fn vignette(w: f64, h: f64) {
    let ctx = context();
    let fade = radial(
        ctx,
        w * 0.53,
        h * 0.45,
        h * 0.07,
        w * 0.5,
        h * 0.52,
        w * 0.63,
    );
    stop(fade, 0.0, "rgba(13,4,24,0)");
    stop(fade, 0.72, "rgba(19,8,26,.23)");
    stop(fade, 1.0, "rgba(12,4,24,.88)");
    gradient(ctx, fade);
    release(fade);
    fill(ctx, 0.0, 0.0, w, h);
    release(ctx);
}

// Silt Relay v10 cabinetTexture in 128 x 160 design units. Project one
// vertical slice at a time using the existing solid rectangle host.
// Each glyph is three columns, with bit 0 at the top, and a space.
fn stencil(kind: i32, i: i32) -> u32 {
    match kind {
        2 => north(i),
        3 => central(i),
        4 => east(i),
        _ => lift(i),
    }
}
// NORTH INTAKE
fn north(i: i32) -> u32 {
    match i {
        12 | 14 | 32 | 34 => 1,
        17 | 41 => 4,
        9 | 37 => 5,
        1 | 29 => 6,
        5 | 24 | 26 | 46 => 17,
        45 => 21,
        10 => 26,
        42 => 27,
        36 | 38 => 30,
        0 | 2 | 4 | 6 | 8 | 13 | 16 | 18 | 25 | 28 | 30 | 33 | 40 | 44 => 31,
        _ => 0,
    }
}
// CENTRAL
fn central(i: i32) -> u32 {
    match i {
        22 | 24 => 1,
        27 | 31 => 5,
        19 => 6,
        35 | 36 => 16,
        11 | 12 | 16 => 17,
        15 => 21,
        28 => 26,
        30 | 32 => 30,
        10 | 14 | 18 | 20 | 23 | 26 | 34 => 31,
        _ => 0,
    }
}
// EAST INTAKE
fn east(i: i32) -> u32 {
    match i {
        14 | 16 | 30 | 32 => 1,
        39 => 4,
        7 | 35 => 5,
        27 => 6,
        4 | 22 | 24 | 44 => 17,
        3 | 11 | 43 => 21,
        10 => 23,
        40 => 27,
        12 => 29,
        6 | 8 | 34 | 36 => 30,
        2 | 15 | 23 | 26 | 28 | 31 | 38 | 42 => 31,
        _ => 0,
    }
}
// SERVICE LIFT
fn lift(i: i32) -> u32 {
    match i {
        42 | 44 | 46 => 1,
        9 | 41 => 5,
        12 | 14 => 15,
        13 | 33 | 34 => 16,
        6 | 16 | 18 | 21 | 22 | 26 | 36 | 38 => 17,
        1 | 5 | 25 => 21,
        0 => 23,
        10 => 26,
        2 => 29,
        4 | 8 | 17 | 20 | 24 | 32 | 37 | 40 | 45 => 31,
        _ => 0,
    }
}
fn dial(ctx: u32, x: f64, w: f64, top: f64, k: f64, u: f64, on: bool) {
    let delta = u - 64.0;
    if delta >= -25.0 && delta <= 25.0 {
        let mut rise = 0.0;
        while rise * rise + delta * delta < 625.0 {
            rise += 1.0;
        }
        color(ctx, "#cfbda9");
        let tick = delta * delta;
        let long = tick < 2.0 || (tick > 115.0 && tick < 166.0) || (tick > 338.0 && tick < 418.0);
        fill(
            ctx,
            x,
            top + (82.0 - rise) * k,
            w,
            if tick > 529.0 {
                (rise + 1.0) * k
            } else if long {
                6.0 * k
            } else {
                2.0 * k
            },
        );
        if (on && delta >= 0.0 && delta <= 11.0) || (!on && delta >= -18.5 && delta <= 0.0) {
            color(ctx, if on { "#a9ebc6" } else { "#ffd08e" });
            fill(
                ctx,
                x,
                top + (81.5 + delta * if on { -1.68 } else { 0.56 }) * k,
                w,
                3.0 * k,
            );
        }
        if tick < 10.0 {
            color(ctx, "#e1c6a2");
            fill(ctx, x, top + 80.0 * k, w, 6.0 * k);
        }
    }
}

fn cabinet(ctx: u32, x: f64, w: f64, top: f64, k: f64, u: f64, kind: i32, on: bool, front: bool) {
    color(ctx, "#191e29");
    fill(ctx, x, top, w, k * 160.0);
    if u < 3.0 || u >= 125.0 {
        return;
    }
    color(ctx, if u < 6.0 { "#ab9585" } else { "#776e72" });
    fill(ctx, x, top + 3.0 * k, w, k * 154.0);
    if u < 8.0 || u >= 120.0 {
        return;
    }
    color(
        ctx,
        if !front {
            "#363642"
        } else if kind == 5 {
            "#3a3f45"
        } else {
            "#51465b"
        },
    );
    fill(ctx, x, top + 7.0 * k, w, k * 143.0);
    color(ctx, "#ad8651");
    fill(ctx, x, top + 150.0 * k, w, k * 4.0);
    if (u >= 10.0 && u < 14.0) || (u >= 114.0 && u < 118.0) {
        color(ctx, "#e3c7a8");
        fill(ctx, x, top + 12.0 * k, w, k * 3.0);
        fill(ctx, x, top + 144.0 * k, w, k * 3.0);
    }
    if u < 16.0 || u >= 112.0 {
        return;
    }
    color(ctx, "#191824");
    fill(ctx, x, top + 18.0 * k, w, 23.0 * k);
    color(ctx, "#a08a72");
    fill(ctx, x, top + 20.0 * k, w, k);
    if front {
        let bits = stencil(kind, ((u - 16.0) * 0.5) as i32);
        color(ctx, "#ffedcc");
        let mut mask = 1;
        let mut y = 24.0;
        while y < 36.0 {
            if bits & mask != 0 {
                fill(ctx, x, top + y * k, w, 2.4 * k);
            }
            mask *= 2;
            y += 2.4;
        }
    } else if u >= 36.0 && u < 92.0 {
        color(ctx, "#bd9063");
        fill(ctx, x, top + 28.0 * k, w, 3.0 * k);
    }
    fittings(ctx, x, w, top, k, u, kind, on, front);
}

fn fittings(ctx: u32, x: f64, w: f64, top: f64, k: f64, u: f64, kind: i32, on: bool, front: bool) {
    if u < 20.0 || u >= 108.0 {
        return;
    }
    if !front {
        color(ctx, "#262632");
        fill(ctx, x, top + 47.0 * k, w, 90.0 * k);
        if u >= 31.0 && u < 97.0 {
            let mut y = 56.0;
            while y < 128.0 {
                color(ctx, "#141723");
                fill(ctx, x, top + y * k, w, 4.0 * k);
                color(ctx, "#696372");
                fill(ctx, x, top + (y + 4.0) * k, w, 1.5 * k);
                y += 8.0;
            }
        }
    } else if kind == 5 {
        color(ctx, "#161d29");
        fill(ctx, x, top + 50.0 * k, w, 89.0 * k);
        if u >= 23.0 && u < 105.0 && (u < 62.0 || u >= 66.0) {
            color(ctx, "#43515b");
            fill(ctx, x, top + 53.0 * k, w, 82.0 * k);
            if u >= 57.0 && u < 71.0 {
                color(ctx, "#b89d71");
                fill(ctx, x, top + 95.0 * k, w, 18.0 * k);
            }
        }
        if u >= 50.0 && u < 78.0 {
            color(ctx, if on { "#a9ebc6" } else { "#ffd08e" });
            fill(ctx, x, top + 45.0 * k, w, 4.0 * k);
        }
    } else {
        instrument(ctx, x, w, top, k, u, on);
    }
}
fn instrument(ctx: u32, x: f64, w: f64, top: f64, k: f64, u: f64, on: bool) {
    color(ctx, "#171927");
    fill(ctx, x, top + 47.0 * k, w, 49.0 * k);
    fill(ctx, x, top + 105.0 * k, w, 27.0 * k);
    if u >= 23.0 && u < 105.0 {
        color(ctx, "#282d38");
        fill(ctx, x, top + 50.0 * k, w, 43.0 * k);
        dial(ctx, x, w, top, k, u, on);
    }
    if u >= 26.0 && u < 102.0 {
        color(ctx, "#796b79");
        let mut y = 108.0;
        while y < 128.0 {
            fill(ctx, x, top + y * k, w, 1.6 * k);
            y += 4.0;
        }
    }
    if (u >= 24.0 && u < 34.0) || (u >= 41.0 && u < 51.0) || (u >= 58.0 && u < 68.0) {
        color(
            ctx,
            if u >= 34.0 {
                "#756178"
            } else if on {
                "#a9ebc6"
            } else {
                "#ffd08e"
            },
        );
        fill(ctx, x, top + 139.0 * k, w, 5.0 * k);
    }
}

// Intersect a ray with the near plane of one axis of a world-aligned box.
fn plane(p: f64, v: f64, c: f64, r: f64) -> f64 {
    if v > 0.000001 {
        (c - r - p) / v
    } else if v < -0.000001 {
        (c + r - p) / v
    } else {
        -1.0
    }
}

// v10 raised_at console pairs. These affect only drawing. Project the
// far edge, deck, near edge and wet riser in that order.
fn deck(
    ctx: u32,
    x: f64,
    px: f64,
    py: f64,
    dx: f64,
    dy: f64,
    proj: f64,
    wall: f64,
    flood: f64,
    cx: f64,
    cy: f64,
) {
    if (dx > -0.000001 && dx < 0.000001 && (px < cx - 1.0 || px > cx + 1.0))
        || (dy > -0.000001 && dy < 0.000001 && (py < cy - 0.5 || py > cy + 0.5))
    {
        return;
    }
    let tx = plane(px, dx, cx, 1.0);
    let ty = plane(py, dy, cy, 0.5);
    let t = if tx > ty { tx } else { ty };
    let ux = if dx > -0.000001 && dx < 0.000001 {
        wall
    } else {
        -plane(px, -dx, cx, 1.0)
    };
    let uy = if dy > -0.000001 && dy < 0.000001 {
        wall
    } else {
        -plane(py, -dy, cy, 0.5)
    };
    let far = if ux < uy { ux } else { uy };
    let end = if far < wall { far } else { wall };
    if end <= t || end <= 0.03 || t >= wall {
        return;
    }
    let dist = if t > 0.03 { t } else { 0.03 };
    let scale = 380.0 / (proj * dist);
    let y = 188.0 + 0.33 * scale;
    let back = 188.0 + 0.33 * 380.0 / (proj * end);
    if back >= 400.0 {
        return;
    }
    let along = if tx > ty {
        py + dy * dist
    } else {
        px + dx * dist
    };
    let rib = (along * 20.0) as i32;
    color(ctx, if rib & 1 == 0 { "#40323c" } else { "#342934" });
    fill(ctx, x, back, 4.0, y - back);
    color(ctx, "#1a15218a");
    let mut row = 1.0;
    while row < 6.0 {
        fill(ctx, x, back + (y - back) * row / 6.0, 4.0, 1.0);
        row += 1.0;
    }
    color(ctx, "#aa7e4c");
    fill(ctx, x, back, 4.0, 1.5);
    if y >= 400.0 {
        return;
    }
    color(ctx, "#302c37");
    fill(ctx, x, y, 4.0, 0.30 * scale);
    color(
        ctx,
        if ((along * 13.0) as i32) & 1 == 0 {
            "#1d1b28"
        } else {
            "#35303a"
        },
    );
    fill(ctx, x, y + 0.06 * scale, 4.0, 0.14 * scale);
    color(ctx, if rib & 1 == 0 { "#c18d54" } else { "#77543d" });
    fill(ctx, x, y - 0.016 * scale, 4.0, scale * 0.016);
    color(ctx, "#dfa861");
    fill(ctx, x, y, 4.0, 1.0 + scale * 0.005);
    waterline(ctx, x, 4.0, y + 0.30 * scale, scale, flood, along * 13.0);
}

fn platforms(
    ctx: u32,
    x: f64,
    px: f64,
    py: f64,
    dx: f64,
    dy: f64,
    proj: f64,
    wall: f64,
    flood: f64,
) {
    deck(ctx, x, px, py, dx, dy, proj, wall, flood, 3.0, 2.5);
    deck(ctx, x, px, py, dx, dy, proj, wall, flood, 7.0, 8.5);
    deck(ctx, x, px, py, dx, dy, proj, wall, flood, 15.0, 10.5);
    deck(ctx, x, px, py, dx, dy, proj, wall, flood, 15.0, 2.5);
}

fn station(
    ctx: u32,
    x: f64,
    px: f64,
    py: f64,
    heading: f64,
    shift: f64,
    kind: i32,
    on: bool,
    wall: f64,
) {
    let cx = if kind == 2 {
        2.5
    } else if kind == 3 {
        6.5
    } else if kind == 4 {
        14.5
    } else {
        15.5
    };
    let cy = if kind == 3 {
        8.5
    } else if kind == 4 {
        10.5
    } else {
        2.5
    };
    let half = if kind == 5 { 0.34 } else { 0.27 };
    let mut sub = 0.0;
    while sub < 4.0 {
        let angle = shift + (sub + 0.5) * 0.00725 / 4.0;
        let dx = crate::cosine(heading + angle);
        let dy = crate::sine(heading + angle);
        let a = plane(px, dx, cx, half);
        let b = plane(py, dy, cy, half);
        let face = b >= a;
        let t = if face { b } else { a };
        let offset = if face {
            (px + t * dx - cx) * if dy < 0.0 { 1.0 } else { -1.0 }
        } else {
            (py + t * dy - cy) * if dx < 0.0 { -1.0 } else { 1.0 }
        };
        if t > 0.03 && t < wall && offset >= -half && offset < half {
            let u = 64.0 + 64.0 * offset / half;
            let scale = 380.0 / (t * crate::cosine(angle));
            let high = scale * if kind == 5 { 0.88 } else { 0.63 };
            let base = 188.0 + 0.33 * scale;
            cabinet(
                ctx,
                x + sub,
                1.0,
                base - high,
                high / 160.0,
                u,
                kind,
                on,
                face || kind == 5,
            );
        }
        sub += 1.0;
    }
}

// The camera sine approximation only wraps one turn. Texture
// coordinates span many turns even in the first room.
fn ripple(a: f64) -> f64 {
    let turn = 6.283185307179586;
    crate::sine(a - ((a / turn) as i32) as f64 * turn)
}

fn waterline(ctx: u32, x: f64, w: f64, bottom: f64, scale: f64, flood: f64, phase: f64) {
    if flood > 0.10 {
        let depth = scale * (flood * 0.235 + 0.006 * ripple(phase));
        color(ctx, "#285e6de8");
        fill(ctx, x, bottom - depth, w, depth);
        color(ctx, "#9de0cfaa");
        fill(ctx, x, bottom - depth, w, 1.0 + scale * 0.004);
    }
}

fn surface(ctx: u32, px: f64, py: f64, heading: f64, flood: f64) {
    if flood <= 0.10 {
        return;
    }
    // Perspective bands of reflections. World phase follows camera motion.
    let shade = linear(ctx, 0.0, 188.0, 0.0, 400.0);
    stop(shade, 0.0, "#537179");
    stop(shade, 0.52, "#345662");
    stop(shade, 1.0, "#233746");
    gradient(ctx, shade);
    release(shade);
    fill(ctx, 0.0, 188.0, 640.0, 212.0);
    let mut row = 1;
    let mut y = 200.0;
    let phase = px * 0.64 + py * 0.83 + heading;
    while y < 400.0 {
        let k = (y - 188.0) * 0.008;
        let mut x = -40.0;
        let mut n = row * 23;
        while x < 640.0 {
            let wave = ripple(phase + x * 0.019 + row as f64);
            let span = (5.0 + (n % 29) as f64) * k;
            color(
                ctx,
                if n % 7 == 0 {
                    "#a0dfce80"
                } else if n % 3 == 0 {
                    "#689b995e"
                } else {
                    "#11243870"
                },
            );
            fill(ctx, x, y + wave * 3.0 * k, span, 0.7 + 1.0 * k);
            x += span + 8.0 + (n % 19) as f64;
            n += 13;
        }
        y += 1.8 + k * 6.0;
        row += 1;
    }
}

fn cladding(ctx: u32, x: f64, top: f64, high: f64, u: f64, side: bool, cell: i32, flood: f64) {
    if u < 0.035 || u > 0.968 || side {
        color(
            ctx,
            if side && u >= 0.035 && u <= 0.968 {
                "#17142648"
            } else {
                "#100f1d89"
            },
        );
        fill(ctx, x, top, 4.0, high);
    }
    let slat = (u * 27.0) as i32;
    color(
        ctx,
        if slat & 1 == 0 {
            "#32183842"
        } else {
            "#f4dadd0d"
        },
    );
    fill(ctx, x, top + high * 0.23, 4.0, high * 0.37);
    color(ctx, "#060f138f");
    fill(ctx, x, top + high * 0.12, 4.0, high * 0.048);
    fill(ctx, x, top + high * 0.79, 4.0, high * 0.09);
    fill(ctx, x, top + high * 0.96, 4.0, high * 0.04);
    color(ctx, "#cedbc739");
    fill(ctx, x, top + high * 0.17, 4.0, high * 0.012);
    if cell % 5 == 1 && u > 0.18 && u < 0.82 {
        color(ctx, "#efb06988");
        fill(ctx, x, top + high * 0.26, 4.0, high * 0.025);
    }
    if u > 0.1 && u < 0.9 {
        color(ctx, "#ce995861");
        fill(ctx, x, top + high * 0.83, 4.0, high * 0.018);
    }
    waterline(ctx, x, 4.0, top + high, high, flood, u * 12.0);
}

/// JS-first adapted renderer. It uses the same map as gameplay rather than
/// copying the tiles into a host-owned array.
pub fn draw(w: f64, h: f64, px: f64, py: f64, heading: f64, flood: f64, relays: u32) {
    ceiling(w, h);
    let ctx = context();
    let horizon = h * 0.47;
    color(ctx, if flood > 0.10 { "#355562" } else { "#3c313a" });
    fill(ctx, 0.0, horizon, w, h - horizon);
    surface(ctx, px, py, heading, flood);
    let columns = 160.0;
    let col = w / columns;
    let mut ix = 0.0;
    while ix < columns {
        let shift = (ix - 80.0) * 0.00725;
        let a = heading + shift;
        let dx = crate::cosine(a);
        let dy = crate::sine(a);
        let mut d = 0.05;
        let mut wx = 0;
        let mut wy = 0;
        let mut kind = 0;
        while d < 26.0 {
            let x = px + dx * d;
            let y = py + dy * d;
            if x < 0.0 || y < 0.0 || x >= 17.0 || y >= 15.0 {
                break;
            }
            let cell_x = x as i32;
            let cell_y = y as i32;
            let tile = crate::tile(cell_x, cell_y);
            if tile == 35 {
                wx = cell_x;
                wy = cell_y;
                break;
            }
            if kind == 0 {
                if tile == 97 {
                    kind = 2;
                }
                if tile == 98 {
                    kind = 3;
                }
                if tile == 99 {
                    kind = 4;
                }
                if tile == 69 {
                    kind = 5;
                }
            }
            d += 0.055;
        }
        let tx = plane(px, dx, wx as f64 + 0.5, 0.5);
        let ty = plane(py, dy, wy as f64 + 0.5, 0.5);
        let t = if tx > ty { tx } else { ty };
        let hit = if t > 0.03 { t } else { d };
        let along = if tx > ty {
            py + dy * hit
        } else {
            px + dx * hit
        };
        let u = along - (along as i32) as f64;
        let z = hit * crate::cosine(shift);
        let high = h * 0.95 / z;
        let x = col * ix;
        let top = horizon - high * 0.37;
        {
            let tone = if z < 1.4 {
                "#775c73"
            } else if z < 3.8 {
                "#604c62"
            } else if z < 7.7 {
                "#483c53"
            } else {
                "#30283d"
            };
            color(ctx, tone);
            fill(ctx, x, top, col + 1.0, high);
            cladding(ctx, x, top, high, u, tx > ty, wx + wy * 3, flood);
        }
        platforms(ctx, x, px, py, dx, dy, crate::cosine(shift), hit, flood);
        if kind > 1 {
            let active = (kind == 2 && relays & 1 != 0)
                || (kind == 3 && relays & 2 != 0)
                || (kind == 4 && relays & 4 != 0)
                || (kind == 5 && relays == 7);
            station(ctx, x, px, py, heading, shift, kind, active, hit);
        }
        ix += 1.0;
    }
    release(ctx);
    vignette(w, h);
}

// North-up, like v10 drawMap. Draw only on demand, from the same tile
// function used for collision and the same station masks as gameplay.
fn chart_mark(ctx: u32, x: f64, y: f64, tile: u32, tuned: u32, fixed: u32) {
    if tile == 69 {
        color(ctx, if tuned == 7 { "#9cf2b3" } else { "#a6afad" });
        fill(ctx, x + 1.0, y + 1.0, 9.0, 9.0);
        color(ctx, "#172831");
        fill(ctx, x + 3.0, y + 3.0, 5.0, 5.0);
    } else {
        let bit = if tile == 97 {
            1
        } else if tile == 98 {
            2
        } else {
            4
        };
        color(
            ctx,
            if tuned & bit != 0 {
                "#9cf2b3"
            } else {
                "#ffcb78"
            },
        );
        fill(ctx, x + 2.0, y + 2.0, 7.0, 7.0);
        if fixed & bit == 0 {
            color(ctx, "#442c30");
            fill(ctx, x + 4.0, y + 4.0, 3.0, 3.0);
        }
    }
}

fn compass(ctx: u32, x: f64, y: f64, heading: f64) {
    let dx = crate::cosine(heading);
    let dy = crate::sine(heading);
    // A dark rim keeps the direction visible against walls and consoles.
    color(ctx, "#0e141e");
    fill(ctx, x - 4.0, y - 4.0, 8.0, 8.0);
    let mut i = 3.0;
    while i < 11.0 {
        fill(ctx, x + i * dx - 2.0, y + i * dy - 2.0, 4.0, 4.0);
        i += 1.0;
    }
    color(ctx, "#fff9dd");
    fill(ctx, x - 3.0, y - 3.0, 6.0, 6.0);
    i = 3.0;
    while i < 11.0 {
        fill(ctx, x + i * dx - 1.0, y + i * dy - 1.0, 2.0, 2.0);
        i += 1.0;
    }
}

pub fn chart(state: u32) {
    let ctx = context();
    let tuned = relay_mask(state);
    let fixed = repaired_mask(state);
    color(ctx, "#9b907a");
    fill(ctx, 435.0, 8.0, 197.0, 175.0);
    color(ctx, "#111927");
    fill(ctx, 436.0, 9.0, 195.0, 173.0);
    let mut row = 0;
    while row < 15 {
        let mut col = 0;
        while col < 17 {
            let tile = crate::tile(col, row);
            let x = 440.0 + 11.0 * col as f64;
            let y = 13.0 + 11.0 * row as f64;
            color(ctx, if tile == 35 { "#725976" } else { "#1e373f" });
            fill(ctx, x + 1.0, y + 1.0, 10.0, 10.0);
            if tile != 35 && tile != 46 {
                chart_mark(ctx, x, y, tile, tuned, fixed);
            }
            col += 1;
        }
        row += 1;
    }
    compass(
        ctx,
        440.0 + 11.0 * player_x(state),
        13.0 + 11.0 * player_y(state),
        heading(state),
    );
    release(ctx);
}
