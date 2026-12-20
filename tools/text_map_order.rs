use std::collections::BTreeMap;

pub fn first(map: &BTreeMap<String, u32>) -> bool {
    map.first_key_value().is_some()
}
