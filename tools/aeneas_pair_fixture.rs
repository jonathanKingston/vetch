pub struct Counter {
    pub value: u32,
}

pub fn advance(c: &mut Counter) -> u32 {
    c.value += 4;
    c.value += 9;
    c.value
}

pub struct Row {
    pub amount: u32,
}

pub fn transfer(dst: &mut Row, src: &mut Row) {
    dst.amount = src.amount;
    src.amount = 31;
}

#[cfg(native_oracle)]
fn main() {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    std::panic::set_hook(Box::new(|_| {}));
    let max = u32::MAX;
    let values = [0, 1, 2, 31, max - 13, max - 12, max - 4, max - 3, max];
    for a in values {
        let mut c = Counter { value: a };
        let result = catch_unwind(AssertUnwindSafe(|| advance(&mut c)));
        let output = result.map_or_else(|_| String::from("null"), |n| n.to_string());
        println!("[0,{a},{output},{}]", c.value);
        for b in values {
            let mut dst = Row { amount: a };
            let mut src = Row { amount: b };
            transfer(&mut dst, &mut src);
            println!("[1,{a},{b},{},{}]", dst.amount, src.amount);
        }
    }
}
