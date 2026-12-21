// Keep the original destructor reachable through a non-exported call.
include!("../../owned_drop.rs");

fn helper(active: bool) {
    release(active);
}

pub fn conditional(take: bool, active: bool) {
    if take {
        helper(active);
    }
}
