// Rebuild: rustc -O string-bank.rs -o /tmp/vetch-string-bank && /tmp/vetch-string-bank > string-bank.wav
// Original physical modelling samples. No input recording or external sample is used.
use std::io::{self, Write};
const RATE: usize = 22_050;
const FRAMES: usize = RATE * 3 / 2;
const ROOTS: [i32; 8] = [28, 40, 47, 54, 61, 73, 85, 96];
fn noise(seed: &mut u32) -> f64 {
    *seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
    f64::from(*seed) / 2147483648.0 - 1.0
}
// A held string has two independently moving parts: the body and the
// bright, slightly unstable edge from the fuzz and speaker resonance.
fn string(midi: i32) -> Vec<f64> {
    use std::f64::consts::TAU;
    let hz = 440.0 * 2.0f64.powf(f64::from(midi - 69) / 12.0);
    let mut seed = 0x64e73ad3u32.wrapping_add(midi as u32 * 331);
    let modes: Vec<_> = (1..=40)
        .map(|k| {
            let n = k as f64;
            let f = hz * n;
            let phase = noise(&mut seed) * TAU;
            let body = match k {
                1 => 1.00,
                2 => 0.44,
                3 => 0.19,
                4 => 0.13,
                _ => 0.020,
            };
            let bell = |center: f64, width: f64| (-0.5 * ((f - center) / width).powi(2)).exp();
            let edge = (0.21 * bell(850.0, 340.0) + 0.34 * bell(2560.0, 550.0))
                * (0.26 + 0.74 * (n * 0.49).sin().abs());
            (n, phase, body, edge)
        })
        .collect();
    let mut dc = 0.0;
    (0..FRAMES)
        .map(|i| {
            let t = i as f64 / RATE as f64;
            let swell = 0.20 + 0.80 * (1.0 - (-28.0 * t).exp()) * (-2.25 * t).exp();
            let ring = (1.0 - (-115.0 * t).exp()) * (-0.39 * t).exp();
            let drift = 0.18 * (1.0 - (-3.0 * t).exp()) * (TAU * 4.9 * t).sin();
            let mut body = 0.0;
            let mut edge = 0.0;
            for &(n, phase, weight, grit) in &modes {
                let a = TAU * hz * n * (t + 0.000015 * (1.0 - (-24.0 * t).exp()))
                    + phase
                    + drift * n.sqrt();
                body += a.sin() * weight * ring;
                edge += (a + 0.24 * (TAU * (2.3 + n * 0.06) * t + phase).sin()).sin()
                    * grit
                    * swell
                    * (1.0 + 0.26 * (TAU * (3.2 + n * 0.20) * t + phase).sin());
            }
            let pick = noise(&mut seed) * 0.14 * (-115.0 * t).exp();
            let x = (1.42 * body + 0.17 * body * body + pick).tanh() * 0.78 + edge * 0.66;
            dc = 0.997 * dc + 0.003 * x;
            (x - dc) * ((1.5 - t) * 19.0).clamp(0.0, 1.0)
        })
        .collect()
}
fn main() -> io::Result<()> {
    let mut data = Vec::with_capacity(FRAMES * ROOTS.len() * 2);
    for n in ROOTS {
        let wave = string(n);
        let peak = wave.iter().map(|x| x.abs()).fold(0.02, f64::max);
        for x in wave {
            let pcm = (x * (0.80 / peak)).clamp(-1.0, 1.0);
            data.extend((pcm * 32766.0).round().to_le_i16());
        }
    }
    let mut w = io::stdout().lock();
    w.write_all(b"RIFF")?;
    w.write_all(&(36 + data.len() as u32).to_le_bytes())?;
    w.write_all(b"WAVEfmt ")?;
    w.write_all(&16u32.to_le_bytes())?;
    w.write_all(&1u16.to_le_bytes())?;
    w.write_all(&1u16.to_le_bytes())?;
    w.write_all(&(RATE as u32).to_le_bytes())?;
    w.write_all(&(RATE as u32 * 2).to_le_bytes())?;
    w.write_all(&2u16.to_le_bytes())?;
    w.write_all(&16u16.to_le_bytes())?;
    w.write_all(b"data")?;
    w.write_all(&(data.len() as u32).to_le_bytes())?;
    w.write_all(&data)
}
trait Pcm {
    fn to_le_i16(self) -> [u8; 2];
}
impl Pcm for f64 {
    fn to_le_i16(self) -> [u8; 2] {
        (self as i16).to_le_bytes()
    }
}
