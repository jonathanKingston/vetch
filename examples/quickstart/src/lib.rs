//! A small score keeper that compiles to a JavaScript ES module.
//! See the "Compile your own crate" section of the repository README.

/// Plain records become JS objects.
pub struct Score {
    pub points: u32,
    pub streak: u32,
}

/// Enums with payloads become `{ $tag, ...fields }` objects.
pub enum Outcome {
    Hit(u32),
    Miss,
}

impl Score {
    /// `&mut self` methods mutate the record in place.
    pub fn apply(&mut self, outcome: Outcome) {
        match outcome {
            Outcome::Hit(value) => {
                self.streak += 1;
                self.points += value * self.streak;
            }
            Outcome::Miss => self.streak = 0,
        }
    }
}

/// Scores `hits` hits in a row, then a miss. Overflow panics, as in Rust.
pub fn play(hits: u32, value: u32) -> u32 {
    let mut score = Score {
        points: 0,
        streak: 0,
    };
    let mut i = 0;
    while i < hits {
        score.apply(Outcome::Hit(value));
        i += 1;
    }
    score.apply(Outcome::Miss);
    score.points
}

/// Adds without panicking, capping the result at `max`.
pub fn clamp_add(a: u32, b: u32, max: u32) -> u32 {
    match a.checked_add(b) {
        Some(sum) => {
            if sum > max {
                max
            } else {
                sum
            }
        }
        None => max,
    }
}
