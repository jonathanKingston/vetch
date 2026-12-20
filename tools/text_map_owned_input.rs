use std::collections::BTreeMap;

pub fn consume(map: BTreeMap<String, u32>) -> usize {
    map.len()
}
