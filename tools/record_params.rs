// Plain record parameters at the export boundary for the generic checker
// (tools/certify_aeneas_units.py): JavaScript passes `{ w: 3, h: 4 }`.
pub struct Size {
    pub w: u32,
    pub h: u32,
}

pub fn difference(s: Size) -> u32 {
    s.w - s.h
}

pub fn wider(s: Size) -> bool {
    s.w > s.h
}

pub struct Gate {
    pub open: bool,
    pub count: u32,
}

pub fn admitted(g: Gate, limit: u32) -> u32 {
    if g.open && g.count < limit { g.count + 1 } else { limit }
}

pub fn grown(s: Size, by: u32) -> Size {
    Size { w: s.w + by, h: s.h + by }
}

pub fn borrowed(s: &Size) -> u32 {
    s.w + s.h
}
