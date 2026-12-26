pub fn parse_u32(text: &str, fallback: u32) -> u32 {
    text.parse::<u32>().unwrap_or(fallback)
}

pub fn parse_i32(text: &str, fallback: i32) -> i32 {
    text.parse::<i32>().unwrap_or(fallback)
}
