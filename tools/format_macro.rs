//! Default Display placeholders with a UTF-8 literal and escaped braces.
pub fn format_label(n: i32, count: u32, active: bool, name: &str) -> String {
    format!("{name} {{{n}}} × {count}: {active}!")
}
