//! The stored form of a `Snapshot`. `encode` writes exactly what
//! `JSON.stringify` writes for the same snapshot record, and `decode` reads that
//! form back. The decoder also accepts raw control characters inside titles.
//! Only string operations that do not expose byte offsets are used, so the
//! emitted JavaScript cannot split a UTF-8 character. This lives with the
//! controller rather than in `src/todo.rs` because Aeneas cannot translate
//! the `str` pattern methods it uses.
#![expect(
    clippy::question_mark,
    clippy::manual_map,
    reason = "`?` and Option::map are outside the emitter subset"
)]
#![expect(
    clippy::assign_op_pattern,
    clippy::redundant_as_str,
    reason = "String's AddAssign and Deref are outside the emitter subset"
)]

use crate::todo::{SavedTask, Snapshot};

struct ParsedNumber {
    value: u32,
    rest: String,
}

struct ParsedText {
    value: String,
    rest: String,
}

struct ParsedTask {
    task: SavedTask,
    rest: String,
}

fn digit_text(digit: u32) -> &'static str {
    match digit {
        0 => "0",
        1 => "1",
        2 => "2",
        3 => "3",
        4 => "4",
        5 => "5",
        6 => "6",
        7 => "7",
        8 => "8",
        9 => "9",
        _ => "",
    }
}

/// `10^(9 - place)` for `place` in `0..10`.
fn place_value(place: u32) -> u32 {
    match place {
        0 => 1_000_000_000,
        1 => 100_000_000,
        2 => 10_000_000,
        3 => 1_000_000,
        4 => 100_000,
        5 => 10_000,
        6 => 1_000,
        7 => 100,
        8 => 10,
        _ => 1,
    }
}

fn encode_number(value: u32) -> String {
    let mut text = String::new();
    let mut rest = value;
    let mut place = 0u32;
    while place < 10 {
        let unit = place_value(place);
        let mut digit = 0u32;
        while !(rest < unit) {
            rest -= unit;
            digit += 1;
        }
        if digit != 0 || place == 9 || !text.as_str().is_empty() {
            text = text + digit_text(digit);
        }
        place += 1;
    }
    text
}

/// Read a JSON integer that fits in a `u32`, without leading zeros.
fn decode_number(text: &str) -> Option<ParsedNumber> {
    let mut value = 0u32;
    let mut digits = 0u32;
    // Borrow each matched suffix until we need an owned remainder for the caller.
    let mut rest = text;
    let mut digit = 0u32;
    while digit < 10 {
        let after = match rest.strip_prefix(digit_text(digit)) {
            Some(after) => after,
            None => {
                digit += 1;
                continue;
            }
        };
        // A leading zero is only valid as the whole number.
        if digits == 1 && value == 0 {
            return None;
        }
        if 429_496_729 < value || value == 429_496_729 && 5 < digit {
            return None;
        }
        let twice = value + value;
        let four = twice + twice;
        value = four + four + twice + digit;
        rest = after;
        digits += 1;
        digit = 0;
    }
    if digits == 0 {
        return None;
    }
    Some(ParsedNumber {
        value,
        rest: String::from(rest),
    })
}

/// The characters `JSON.stringify` escapes, by code: the C0 controls, then the
/// quotation mark and the reverse solidus.
fn escaped_count() -> u32 {
    34
}

fn escaped_char(code: u32) -> &'static str {
    match code {
        0 => "\u{0}",
        1 => "\u{1}",
        2 => "\u{2}",
        3 => "\u{3}",
        4 => "\u{4}",
        5 => "\u{5}",
        6 => "\u{6}",
        7 => "\u{7}",
        8 => "\u{8}",
        9 => "\u{9}",
        10 => "\u{a}",
        11 => "\u{b}",
        12 => "\u{c}",
        13 => "\u{d}",
        14 => "\u{e}",
        15 => "\u{f}",
        16 => "\u{10}",
        17 => "\u{11}",
        18 => "\u{12}",
        19 => "\u{13}",
        20 => "\u{14}",
        21 => "\u{15}",
        22 => "\u{16}",
        23 => "\u{17}",
        24 => "\u{18}",
        25 => "\u{19}",
        26 => "\u{1a}",
        27 => "\u{1b}",
        28 => "\u{1c}",
        29 => "\u{1d}",
        30 => "\u{1e}",
        31 => "\u{1f}",
        32 => "\"",
        33 => "\\",
        _ => "",
    }
}

/// The escape `JSON.stringify` writes for `escaped_char(code)`, after `\`.
fn escape_body(code: u32) -> &'static str {
    match code {
        0 => "u0000",
        1 => "u0001",
        2 => "u0002",
        3 => "u0003",
        4 => "u0004",
        5 => "u0005",
        6 => "u0006",
        7 => "u0007",
        8 => "b",
        9 => "t",
        10 => "n",
        11 => "u000b",
        12 => "f",
        13 => "r",
        14 => "u000e",
        15 => "u000f",
        16 => "u0010",
        17 => "u0011",
        18 => "u0012",
        19 => "u0013",
        20 => "u0014",
        21 => "u0015",
        22 => "u0016",
        23 => "u0017",
        24 => "u0018",
        25 => "u0019",
        26 => "u001a",
        27 => "u001b",
        28 => "u001c",
        29 => "u001d",
        30 => "u001e",
        31 => "u001f",
        32 => "\"",
        33 => "\\",
        _ => "",
    }
}

fn encode_text(text: &str) -> String {
    let mut escaped = String::from(text);
    // The reverse solidus (the last code) goes first, so later escapes keep
    // their own.
    let mut code = escaped_count();
    while 0 < code {
        code -= 1;
        let escape = String::from("\\") + escape_body(code);
        escaped = escaped
            .as_str()
            .replace(escaped_char(code), escape.as_str());
    }
    String::from("\"") + escaped.as_str() + "\""
}

/// Whether `text` ends in an odd number of `\`, so a following `"` is escaped.
fn escapes_next(text: &str) -> bool {
    let mut rest = text;
    let mut odd = false;
    loop {
        match rest.strip_suffix("\\") {
            Some(before) => {
                rest = before;
                odd = !odd;
            }
            None => return odd,
        }
    }
}

fn decode_escapes(raw: &str) -> Option<String> {
    let mut value = String::new();
    let mut rest = raw;
    loop {
        match rest.split_once("\\") {
            Some((before, after)) => {
                value = value + before;
                let mut code = 0u32;
                loop {
                    if code == escaped_count() {
                        return None;
                    }
                    match after.strip_prefix(escape_body(code)) {
                        Some(next) => {
                            value = value + escaped_char(code);
                            rest = next;
                            break;
                        }
                        None => code += 1,
                    }
                }
            }
            None => return Some(value + rest),
        }
    }
}

/// Read a JSON string with the escapes `JSON.stringify` writes.
fn decode_text(text: &str) -> Option<ParsedText> {
    let mut rest = match text.strip_prefix("\"") {
        Some(body) => body,
        None => return None,
    };
    let mut raw = String::new();
    loop {
        match rest.split_once("\"") {
            Some((before, after)) => {
                raw = raw + before;
                rest = after;
                if !escapes_next(before) {
                    break;
                }
                raw = raw + "\"";
            }
            None => return None,
        }
    }
    match decode_escapes(raw.as_str()) {
        Some(value) => Some(ParsedText {
            value,
            rest: String::from(rest),
        }),
        None => None,
    }
}

fn decode_bool(text: &str) -> Option<ParsedNumber> {
    match text.strip_prefix("true") {
        Some(rest) => Some(ParsedNumber {
            value: 1,
            rest: String::from(rest),
        }),
        None => match text.strip_prefix("false") {
            Some(rest) => Some(ParsedNumber {
                value: 0,
                rest: String::from(rest),
            }),
            None => None,
        },
    }
}

fn decode_task(text: &str) -> Option<ParsedTask> {
    let rest = match text.strip_prefix("{\"id\":") {
        Some(rest) => rest,
        None => return None,
    };
    let id = match decode_number(rest) {
        Some(id) => id,
        None => return None,
    };
    let rest = match id.rest.as_str().strip_prefix(",\"completed\":") {
        Some(rest) => rest,
        None => return None,
    };
    let completed = match decode_bool(rest) {
        Some(completed) => completed,
        None => return None,
    };
    let rest = match completed.rest.as_str().strip_prefix(",\"title\":") {
        Some(rest) => rest,
        None => return None,
    };
    let title = match decode_text(rest) {
        Some(title) => title,
        None => return None,
    };
    match title.rest.as_str().strip_prefix("}") {
        Some(rest) => Some(ParsedTask {
            task: SavedTask {
                id: id.value,
                completed: completed.value == 1,
                title: title.value,
            },
            rest: String::from(rest),
        }),
        None => None,
    }
}

pub fn encode(saved: &Snapshot) -> String {
    let mut text = String::from("{\"version\":")
        + encode_number(saved.version).as_str()
        + ",\"next_id\":"
        + encode_number(saved.next_id).as_str()
        + ",\"tasks\":[";
    let mut i = 0u32;
    while (i as usize) < saved.tasks.len() {
        let task = &saved.tasks[i as usize];
        if 0 < i {
            text = text + ",";
        }
        let completed = if task.completed { "true" } else { "false" };
        text = text
            + "{\"id\":"
            + encode_number(task.id).as_str()
            + ",\"completed\":"
            + completed
            + ",\"title\":"
            + encode_text(task.title.as_str()).as_str()
            + "}";
        i += 1;
    }
    text + "]}"
}

pub fn decode(text: &str) -> Option<Snapshot> {
    let rest = match text.strip_prefix("{\"version\":") {
        Some(rest) => rest,
        None => return None,
    };
    let version = match decode_number(rest) {
        Some(version) => version,
        None => return None,
    };
    let rest = match version.rest.as_str().strip_prefix(",\"next_id\":") {
        Some(rest) => rest,
        None => return None,
    };
    let next_id = match decode_number(rest) {
        Some(next_id) => next_id,
        None => return None,
    };
    let mut rest = match next_id.rest.as_str().strip_prefix(",\"tasks\":[") {
        Some(rest) => String::from(rest),
        None => return None,
    };
    let mut tasks = Vec::new();
    let mut more = match rest.as_str().strip_prefix("]") {
        Some(after) => {
            rest = String::from(after);
            false
        }
        None => true,
    };
    while more {
        let parsed = match decode_task(rest.as_str()) {
            Some(parsed) => parsed,
            None => return None,
        };
        tasks.push(parsed.task);
        rest = match parsed.rest.as_str().strip_prefix(",") {
            Some(after) => String::from(after),
            None => {
                more = false;
                match parsed.rest.as_str().strip_prefix("]") {
                    Some(after) => String::from(after),
                    None => return None,
                }
            }
        };
    }
    let complete = match rest.as_str().strip_prefix("}") {
        Some(after) => after.is_empty(),
        None => false,
    };
    if !complete {
        return None;
    }
    Some(Snapshot {
        version: version.value,
        next_id: next_id.value,
        tasks,
    })
}
