use std::collections::BTreeMap;

pub fn aliased(left: &mut BTreeMap<String, u32>, right: &mut BTreeMap<String, u32>) -> usize {
    left.len() + right.len()
}
