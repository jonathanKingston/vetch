// Compiled beside the original Oxc modules and the private syn helper.
#![allow(dead_code)]
mod characters;
mod line_terminator;
include!("syn_private.rs");

use std::io::{self, Write};

fn main() {
    // The header holds syn's empty-input fallback. For each Unicode scalar
    // write Oxc, ASCII-only and full XID bits and syn's first character as u32.
    let mut rows = Vec::new();
    rows.extend_from_slice(&(next_chr("") as u32).to_le_bytes());
    for ch in (0..=char::MAX as u32).filter_map(char::from_u32) {
        let start = unicode_ident::is_xid_start(ch);
        let more = unicode_ident::is_xid_continue(ch);
        let mask = u8::from(line_terminator::is_regular_line_terminator(ch))
            | (u8::from(line_terminator::is_irregular_line_terminator(ch)) << 1)
            | (u8::from(line_terminator::is_line_terminator(ch)) << 2)
            | (u8::from(characters::is_line_terminator(ch)) << 3)
            | (u8::from(ch.is_ascii() && start) << 4)
            | (u8::from(ch.is_ascii() && more) << 5)
            | (u8::from(start) << 6)
            | (u8::from(more) << 7);
        rows.push(mask);
        let mut input = [b'X'; 5];
        let len = ch.encode_utf8(&mut input).len();
        let text = std::str::from_utf8(&input[..=len]).unwrap();
        rows.extend_from_slice(&(next_chr(text) as u32).to_le_bytes());
    }
    io::stdout().write_all(&rows).unwrap();
}
