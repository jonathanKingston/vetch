mod format_macro;

fn main() {
    for n in [i32::MIN, -42, -1, 0, 1, i32::MAX] {
        for count in [0, 1, 42, u32::MAX] {
            for active in [false, true] {
                for name in ["", "🦀", "{x}"] {
                    let label = format_macro::format_label(n, count, active, name);
                    println!("{n}\t{count}\t{active}\t{name}\t{label}");
                }
            }
        }
    }
}
