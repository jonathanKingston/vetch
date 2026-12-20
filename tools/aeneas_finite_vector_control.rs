// A distinct finite caller. Both the bound and the selected result differ
// from the existing two-row observation fixture.
struct Point {
    key: u32,
    #[allow(dead_code)]
    label: String,
}

struct Data {
    points: Vec<Point>,
    start: u32,
}

fn build_data() -> Data {
    let mut points = Vec::new();
    points.push(Point {
        key: 9,
        label: String::from("🗺"),
    });
    points.push(Point {
        key: 37,
        label: String::from("a\0b"),
    });
    points.push(Point {
        key: 101,
        label: String::from("ñ\0é"),
    });
    Data { points, start: 2 }
}

fn choose(point: &Point, n: u32) -> u32 {
    if n == 0 { point.key } else { n }
}

pub fn sample(active: bool) -> u32 {
    let data = build_data();
    let mut answer = data.start;
    let mut cursor = 0u32;
    while (cursor as usize) < data.points.len() {
        let point = &data.points[cursor as usize];
        let n = if active { point.key } else { 11 };
        answer = choose(point, n);
        cursor += 1;
    }
    answer
}

#[cfg(native_oracle)]
fn main() {
    assert_eq!(sample(false), 11);
    assert_eq!(sample(true), 101);
}
