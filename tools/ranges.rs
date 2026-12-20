// `for` loops over `a..b` and `a..=b` in the default emitter.

pub fn sum(start: u32, end: u32) -> u32 {
    let mut total = 0;
    for value in start..end {
        total += value;
    }
    total
}

pub fn count_inclusive(start: u32, end: u32) -> u32 {
    let mut count = 0;
    let mut last = 0;
    for value in start..=end {
        count += 1;
        last = value;
    }
    count ^ last
}

pub fn signed_sum(start: i32, end: i32) -> i32 {
    let mut total = 0;
    for value in start..=end {
        total += value;
    }
    total
}

pub fn first_multiple(start: u32, end: u32, divisor: u32) -> u32 {
    for value in start..end {
        if value % divisor == 0 {
            return value;
        }
    }
    end
}

pub fn grid(width: u32, height: u32) -> u32 {
    let mut cells = 0;
    for row in 0..height {
        for column in 0..width {
            cells += row * width + column;
        }
    }
    cells
}

pub fn countdown(start: i32, end: i32) -> i32 {
    let mut steps = 0;
    for _ in end..start {
        steps -= 1;
    }
    steps
}
