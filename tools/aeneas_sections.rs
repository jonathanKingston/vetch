pub struct Sample {
    pub tag: u32,
    pub active: bool,
}

pub fn flip(x: &mut Sample) {
    x.active = !x.active;
}

pub fn one(x: Sample, y: Sample) -> u32 {
    x.tag + y.tag
}

pub fn put(x: &mut Sample, tag: u32) {
    x.tag = tag;
}

pub fn difference(x: Sample, y: Sample) -> u32 {
    x.tag - y.tag
}
