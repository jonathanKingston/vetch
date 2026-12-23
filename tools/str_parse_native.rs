mod str_parse;

fn main() {
    for text in std::env::args().skip(1) {
        for fallback in [0, 17] {
            println!(
                "{} {}",
                str_parse::parse_u32(&text, fallback),
                str_parse::parse_i32(&text, -(fallback as i32))
            );
        }
    }
}
