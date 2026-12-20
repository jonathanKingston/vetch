#[allow(dead_code)]
mod generics;

fn main() {
    let words = [i32::MIN, -100, -1, 0, 1, 50, i32::MAX];
    for x in words {
        for y in words {
            let pair = generics::make_pair(x, y);
            println!("[{x},{y},{},{}]", pair.left, pair.right);
        }
    }
}
