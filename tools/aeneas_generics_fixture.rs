// Generic functions and static trait dispatch on primitive receivers, certified
// on the compact-control route by tools/certify_aeneas_units.py. The exporter
// inlines each generic call at its closed type and instance arguments; the
// certificate proves the inlined tree equals the generic Aeneas function.

pub trait Size {
    fn size(self) -> u32;

    // A default method reaching a required one through `Self`.
    fn padded(self) -> u32
    where
        Self: Sized,
    {
        self.size() + 1
    }
}

impl Size for u32 {
    fn size(self) -> u32 {
        self
    }
}

impl Size for bool {
    fn size(self) -> u32 {
        if self { 1 } else { 0 }
    }

    // Overrides the default.
    fn padded(self) -> u32 {
        if self { 3 } else { 2 }
    }
}

fn measure<T: Size + Copy>(value: T) -> u32 {
    value.size()
}

// Passes its own clause on to another generic function.
fn forward<T: Size + Copy>(value: T) -> u32 {
    measure(value) + value.padded()
}

pub fn sizes(value: u32, flag: bool) -> u32 {
    measure(value) + measure(flag)
}

pub fn padded(value: u32, flag: bool) -> u32 {
    forward(value) + forward(flag)
}
