#[allow(dead_code)]
mod llbc_app_drop_witness_fixture;

use llbc_app_drop_witness_fixture::{Task, retain_task_drop};

fn main() {
    for id in [0, 1, u32::MAX] {
        for title in ["", "Grüße", "📚", "a\0b"] {
            let task = Task {
                id,
                title: title.to_owned(),
            };
            let () = retain_task_drop(task);
            println!("ok");
        }
    }
}
