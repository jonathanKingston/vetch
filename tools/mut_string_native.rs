mod mut_string;

fn main() {
    let mut args = std::env::args().skip(1);
    while let Some(initial) = args.next() {
        let suffix = args.next().unwrap();
        let reset: bool = args.next().unwrap().parse().unwrap();
        let mut cell = initial.clone();
        mut_string::append(&mut cell, &suffix, reset);
        print!("{cell}\0");
        mut_string::append(&mut cell, &suffix, false);
        print!("{cell}\0");
        print!("{}\0", mut_string::decorate(initial, &suffix, reset));
    }
}
