// Compile the unchanged public roots into a separate native oracle.
include!("mixed_text_reads.rs");

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for x in [
        "",
        " ",
        "\u{85}\u{3000}\t\n",
        "\u{feff}",
        "\u{a0}a b\u{205f}",
        "\u{85}old\u{85}",
        "\u{feff}old\u{feff}",
        "\0",
        "\nold\r\n",
        "\u{200b}",
        "éé",
        "a\u{301}old🍂",
        "🚴🏽",
        " oldold old ",
        "$&é\0",
        "a\0b",
        "\u{10ffff}",
        "\u{3000}old🍂\u{2000}",
        "\tअ旧\n",
    ] {
        println!("{:?}", [x.as_bytes(), norm(x).as_bytes()]);
    }
    for v in [
        vec![],
        vec![false],
        vec![true],
        vec![false, true],
        vec![true, false],
    ] {
        match std::panic::catch_unwind(|| bit(v)) {
            Ok(answer) => println!("{answer}"),
            Err(_) => println!("panic"),
        }
    }
}
