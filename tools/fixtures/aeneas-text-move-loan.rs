// Negative-only extension of the exact native programs. Keep the same
// nominal String declarations and allow both roles in a single extraction.
include!("../aeneas_text_moves.rs");

// Same functional return as keep, but the result belongs to the caller's loan.
pub fn leave(_input: &mut String) {}
