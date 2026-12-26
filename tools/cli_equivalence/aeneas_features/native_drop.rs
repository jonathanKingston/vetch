// Reuse the exact Rust source that supplied the negative Charon fixture.
mod indirect_drop;

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    indirect_drop::release(false);
    indirect_drop::conditional(false, true);
    indirect_drop::conditional(true, false);
    let error = std::panic::catch_unwind(|| indirect_drop::release(true))
        .expect_err("the guard must panic when dropped");
    assert_eq!(error.downcast_ref::<&str>(), Some(&"observable destructor"));
    let error = std::panic::catch_unwind(|| indirect_drop::conditional(true, true))
        .expect_err("the indirect call must still drop the guard");
    assert_eq!(error.downcast_ref::<&str>(), Some(&"observable destructor"));
    println!("inactive returned, active panicked on drop");
}
