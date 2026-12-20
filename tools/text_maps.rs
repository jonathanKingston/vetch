use std::collections::BTreeMap;

pub fn definitions() -> BTreeMap<String, u32> {
    BTreeMap::new()
}

pub fn definition_slot(index: &mut BTreeMap<String, u32>, label: &str, commit: bool) -> u32 {
    if index.contains_key(label) {
        return 0;
    }
    let handle = index.len() as u32 + 1;
    if commit {
        index.insert(label.to_owned(), handle);
    }
    handle
}

pub fn replace(index: &mut BTreeMap<String, u32>, label: &str, value: u32) -> Option<u32> {
    index.insert(label.to_owned(), value)
}
