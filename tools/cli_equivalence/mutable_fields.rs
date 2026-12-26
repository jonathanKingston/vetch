struct Row {
    x: u32,
}

pub fn rebound(a: u32, b: u32) -> u32 {
    let mut first = Row { x: a };
    let mut second = Row { x: b };
    let mut p = &mut first;
    let slot = &mut p.x;
    p = &mut second;
    *slot = 7;
    p.x += 1;
    first.x * 100 + second.x
}

struct Label {
    text: String,
}

pub fn append(a: &str, b: &str) -> String {
    let mut first = Label { text: a.to_owned() };
    let mut second = Label { text: b.to_owned() };
    let mut p = &mut first;
    p.text.push_str({
        p = &mut second;
        "x"
    });
    p.text.push('🦀');
    first.text + "/" + &second.text
}
