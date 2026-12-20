// Nested record results for the generic checker (tools/certify_aeneas_units.py).
pub struct Inner {
    pub value: u32,
    pub enabled: bool,
}

pub struct Outer {
    pub before: Inner,
    pub after: Inner,
}

pub fn pair(value: u32, enabled: bool) -> Outer {
    Outer {
        before: Inner { value, enabled },
        after: Inner {
            value: value + 1,
            enabled: !enabled,
        },
    }
}

pub fn choose(value: u32, pick: bool) -> Outer {
    if pick {
        Outer {
            before: Inner { value, enabled: true },
            after: Inner { value: 0, enabled: false },
        }
    } else {
        Outer {
            before: Inner { value: 0, enabled: false },
            after: Inner { value, enabled: true },
        }
    }
}
