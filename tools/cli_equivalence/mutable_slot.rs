pub fn bump(items: &mut Vec<u8>, index: u32, write: bool) -> u8 {
    let slot = &mut items[index as usize];
    if write {
        *slot += 1;
        items[index as usize]
    } else {
        0
    }
}
