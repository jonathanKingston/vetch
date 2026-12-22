//! Native oracle for the same registry packages that Charon extracts directly.
use minimal_lexical::mask;
use nom::character;
use oxc_data_structures::{branch_hints, str::const_str_eq};
use std::panic;

fn main() {
    // One digit per scalar keeps the exhaustive oracle in one compact row.
    let xid: String = ('\0'..=char::MAX)
        .map(|ch| {
            let start = u8::from(unicode_ident::is_xid_start(ch));
            let cont = u8::from(unicode_ident::is_xid_continue(ch));
            char::from(b'0' + start + 2 * cont)
        })
        .collect();
    println!("{xid}");

    for byte in 0..=u8::MAX {
        println!(
            "{byte}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            character::is_alphabetic(byte),
            character::is_digit(byte),
            character::is_hex_digit(byte),
            character::is_oct_digit(byte),
            character::is_alphanumeric(byte),
            character::is_space(byte),
            character::is_newline(byte),
            vsimd::hex::unhex(byte),
            percent_encoding::percent_encode_byte(byte),
        );
    }

    // The wire format is tab-separated. Include embedded NULs, equal-length
    // UTF-8 sequences, combining marks, and different final bytes.
    let words = [
        "", "a", "ab", "ac", "a\0b", "a\0c", "é", "e\u{301}", "漢", "漢字", "😀", "😁", "a😀b",
        "a😀c",
    ];
    for left in words {
        for right in words {
            println!("{left}\t{right}\t{}", const_str_eq(left, right));
        }
    }

    for cond in [false, true] {
        println!(
            "{cond}\t{}\t{}",
            branch_hints::likely(cond),
            branch_hints::unlikely(cond)
        );
    }

    // 64 is valid for the two masks and panics for the single bit. Values above
    // JavaScript's safe integer range exercise the BigInt boundary.
    panic::set_hook(Box::new(|_| {}));
    let large = [
        127,
        128,
        255,
        256,
        1 << 32,
        (1 << 53) + 1,
        1 << 63,
        u64::MAX,
    ];
    for width in (0..=65).chain(large) {
        let outcome = |op: fn(u64) -> u64| {
            panic::catch_unwind(|| op(width))
                .map_or_else(|_| "panic".to_owned(), |value| value.to_string())
        };
        println!(
            "{width}\t{}\t{}\t{}",
            outcome(mask::lower_n_halfway),
            outcome(mask::lower_n_mask),
            outcome(mask::nth_bit)
        );
    }

    // This public function uses Wrapping<u32> intermediates. Exercise all
    // four inputs including products too large for exact JS Number arithmetic.
    let displace = |[a, b, c, d]: [u32; 4]| {
        println!("{a}\t{b}\t{c}\t{d}\t{}", phf_shared::displace(a, b, c, d));
    };
    let edges = [
        0,
        1,
        2,
        31,
        65_535,
        65_536,
        i32::MAX as u32,
        1 << 31,
        u32::MAX - 1,
        u32::MAX,
    ];
    for a in edges {
        for b in edges {
            for c in edges {
                for d in edges {
                    displace([a, b, c, d]);
                }
            }
        }
    }
    let mut seed = 9_283_711u32;
    for _ in 0..4096 {
        displace(std::array::from_fn(|_| {
            seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            seed
        }));
    }

    // Preserve the Rust input widths through the Number and BigInt boundary.
    let reduction_inputs = edges.into_iter().chain([255]);
    for left in reduction_inputs.clone() {
        for right in reduction_inputs.clone() {
            let value = phf_shared::ptrhash::fast_reduct32(left, right);
            println!("reduct\t{left}\t{right}\t{value}");
        }
    }
    let wide_inputs = [
        0,
        1,
        2,
        254,
        255,
        256,
        65_535,
        65_536,
        u64::from(u32::MAX),
        1 << 32,
        (1 << 53) - 1,
        1 << 53,
        (1 << 53) + 1,
        1 << 63,
        u64::MAX - 1,
        u64::MAX,
    ];
    for left in wide_inputs {
        for right in [0, 1, 2, 127, 128, 253, 254, 255] {
            let value = phf_shared::ptrhash::hash_pilot(left, right);
            println!("pilot\t{left}\t{right}\t{value}");
        }
    }

    // Exhaust the entire (one byte, needle) domain and include repeated,
    // non-UTF-8 and non-ASCII data. Both accumulator widths must agree.
    let counts = |bytes: &[u8]| {
        use std::fmt::Write;
        let mut line = String::new();
        for byte in bytes {
            write!(line, "{byte:02x}").unwrap();
        }
        write!(line, "\t{}", bytecount::naive_num_chars(bytes)).unwrap();
        for needle in 0..=u8::MAX {
            // Only Rust runs the optimized dispatch. The shared emitter
            // compiles the two safe folds from the same locked package.
            let count = bytecount::count(bytes, needle);
            assert_eq!(bytecount::naive_count(bytes, needle), count);
            assert_eq!(bytecount::naive_count_32(bytes, needle), count);
            write!(line, "\t{count}").unwrap();
        }
        println!("{line}");
    };
    counts(&[]);
    for byte in 0..=u8::MAX {
        counts(&[byte]);
    }
    counts(&(0..=u8::MAX).collect::<Vec<_>>());
    counts(&[0xff; 257]);
    counts(&[0x80, 0xbf, 0xc0, 0xf0, 0x9f, 0x80, 0, 0xff]);
    counts("🦀é\0🦀".as_bytes());

    // Straddle word, SIMD and 255-word boundaries. Include long runs of
    // one byte interspersed with distinct values to expose tail errors.
    let bytes: Vec<_> = (0..=8 * 255)
        .map(|i| if i % 7 == 0 { i as u8 } else { 0xff })
        .collect();
    for boundary in [4, 8, 16, 32, 4 * 255, 8 * 255] {
        for length in boundary - 1..=boundary + 1 {
            counts(&bytes[..length]);
        }
    }
}
