#![forbid(unsafe_code)]

use percent_encoding::{percent_decode, percent_decode_str};

// An independent description of the two nibbles, including non-ASCII bytes.
fn nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'A'..=b'F' => Some(b - b'A' + 10),
        b'a'..=b'f' => Some(b - b'a' + 10),
        _ => None,
    }
}

fn check(input: &[u8]) -> bool {
    let [b'!', b'%', tail @ ..] = input else {
        unreachable!()
    };
    let byte = match tail {
        [a, b] => nibble(*a).zip(nibble(*b)).map(|(h, l)| (h << 4) | l),
        _ => None,
    };
    let first = byte.unwrap_or(b'%');
    let remaining = if byte.is_some() { &[][..] } else { tail };

    // Observe the helper through its actual public caller at a nonzero offset.
    let mut decoded = percent_decode(input);
    assert_eq!(decoded.next(), Some(b'!'));
    assert_eq!(decoded.next(), Some(first), "{input:?}");
    assert_eq!(decoded.size_hint().1, Some(remaining.len()), "{input:?}");
    assert!(decoded.eq(remaining.iter().copied()), "{input:?}");
    if let Ok(s) = std::str::from_utf8(input) {
        assert!(
            percent_decode_str(s).eq([b'!', first].into_iter().chain(remaining.iter().copied()))
        );
    }
    byte.is_some()
}

fn main() {
    let mut successes = 0;
    assert!(!check(b"!%"));
    for a in u8::MIN..=u8::MAX {
        assert_eq!(char::from(a).to_digit(16), nibble(a).map(u32::from));
        assert!(!check(&[b'!', b'%', a]));
        for b in u8::MIN..=u8::MAX {
            successes += usize::from(check(&[b'!', b'%', a, b]));
        }
    }
    assert_eq!(successes, 22 * 22);
    println!("Native percent-decoding passed for 65536 byte pairs and 257 truncations");
}
