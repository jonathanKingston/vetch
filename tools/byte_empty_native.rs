mod byte_empty;

fn main() {
    let data: Vec<u8> = (0..8192).map(|i| (i * 31 + 7) as u8).collect();
    for offset in [0, 1, 255, 256, 2048] {
        for len in (0..=256).chain([511, 512, 1023, 1024, 4096]) {
            let bytes = &data[offset..offset + len];
            println!("{offset} {len} {}", byte_empty::byte_empty(bytes));
        }
    }
}
