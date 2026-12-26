//! Shared typed LLBC decoder and experimental scalar frontend.
#[cfg(test)]
extern crate self as llbc_emit_js;
pub mod aeneas_apply;
pub mod aeneas_change_apply;
pub mod aeneas_change_set_all;
pub mod aeneas_click;
pub mod aeneas_core;
pub mod aeneas_double_click;
pub mod aeneas_drain;
pub mod aeneas_event_prefix;
mod aeneas_finish_keyboard;
pub mod aeneas_hash_change;
pub mod aeneas_indexed_removal;
pub mod aeneas_mount_caller;
pub mod aeneas_mount_listeners;
pub mod aeneas_on_event;
pub mod aeneas_restore_prefix;
pub mod aeneas_set_all;
pub mod aeneas_submit;
pub mod aeneas_title_edit;
pub mod compilation;
pub mod llbc;
pub(crate) mod llbc_callback_targets;
mod llbc_generated_clone;
pub mod llbc_host_capabilities;
pub mod mono_llbc;
pub mod option_bindings;
pub mod public_roots;
pub mod publication;
pub mod scalar_core;

mod external_core;
mod llbc_specialization;
mod llbc_unit;
mod wire_targets;

pub mod declarations;

/// Checked source storage planning; source admission requires its checked per-function plan.
pub mod llbc_storage_plan;

/// Lowercase SHA-256 hex with two digits per byte, including leading zeroes.
#[doc(hidden)]
pub fn sha256_hex(bytes: impl AsRef<[u8]>) -> String {
    use sha2::{Digest, Sha256};

    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut encoded = String::with_capacity(64);
    for byte in Sha256::digest(bytes) {
        encoded.push(char::from(HEX[usize::from(byte >> 4)]));
        encoded.push(char::from(HEX[usize::from(byte & 0x0f)]));
    }
    encoded
}

#[cfg(test)]
#[test]
fn sha256_hex_preserves_lowercase_and_leading_zeroes() {
    assert_eq!(
        sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    );
    assert_eq!(
        sha256_hex(b"39"),
        "0b918943df0962bc7a1824c0555a389347b4febdc7cf9d1254406d80ce44e3f9",
    );
}
