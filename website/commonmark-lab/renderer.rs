// Block and inline scanning over normalized UTF-8 in the word arena.
#[repr(C)]
pub struct Op {
    pub kind: u32,
    pub start: u32,
    pub end: u32,
    pub next: u32,
    pub arg: u32,
}

fn op(kind: u32, start: u32, end: u32, next: u32, arg: u32) -> Op {
    Op {
        kind,
        start,
        end,
        next,
        arg,
    }
}

fn at(b: u32, i: u32) -> u32 {
    if b + i < super::load_word(1) {
        super::load_word(b + i)
    } else {
        0
    }
}

fn run(b: u32, i: u32, c: u32) -> u32 {
    let mut j = i;
    while at(b, j) == c && c != 0 {
        j += 1;
    }
    j
}

fn space(c: u32) -> bool {
    c == 32 || c == 9
}

fn skip(b: u32, i: u32) -> u32 {
    let mut j = i;
    while space(at(b, j)) {
        j += 1;
    }
    j
}

fn trim(b: u32, i: u32, end: u32) -> u32 {
    let mut j = end;
    while j > i && space(at(b, j - 1)) {
        j -= 1;
    }
    j
}

fn digit(c: u32) -> bool {
    c > 47 && c < 58
}

// 0 blank, 1 paragraph, 2 ATX, 3 rule, 4 setext candidate, 5 fence,
// 6 indented code, 7 quote, 8 bullet, 9 ordered, 10 possible HTML.
// Input is a single physical line. arg holds level, rule count or marker.
pub fn block(b: u32, len: u32) -> Op {
    let i = skip(b, 0);
    if i == len {
        return op(0, i, i, len, 0);
    }
    if i > 3 || run(b, 0, 32) < i {
        let mut indent = run(b, 0, 32);
        if indent < 4 {
            indent += 1;
        } else {
            indent = 4;
        }
        return op(6, indent, len, len, 0);
    }
    let end = trim(b, i, len);
    let c = at(b, i);
    let j = run(b, i, c);
    let n = j - i;
    other_block(b, len, i, end, c, j, n)
}

fn other_block(b: u32, len: u32, i: u32, end: u32, c: u32, j: u32, n: u32) -> Op {
    if c == 35 && n < 7 && (j == end || space(at(b, j))) {
        let start = skip(b, j);
        let mut stop = end;
        while stop > start && at(b, stop - 1) == 35 {
            stop -= 1;
        }
        if stop == start || space(at(b, stop - 1)) {
            return op(2, start, trim(b, start, stop), len, n);
        }
        if !(start < end) {
            return op(2, end, end, len, n);
        }
        return op(2, start, end, len, n);
    }
    if (c == 96 || c == 126) && n > 2 {
        let mut k = j;
        while k < end && (c == 126 || at(b, k) != 96) {
            k += 1;
        }
        if k == end {
            return op(5, j, end, i, c);
        }
    }
    rule(b, len, i, end, c, j, n)
}

fn rule(b: u32, len: u32, i: u32, end: u32, c: u32, j: u32, n: u32) -> Op {
    if (c == 45 || c == 61) && j == end {
        return op(4, i, end, n, c);
    }
    if c == 42 || c == 45 || c == 95 {
        let mut count = 0u32;
        let mut k = i;
        while at(b, k) == c {
            count += 1;
            k = skip(b, k + 1);
        }
        if k == len && count > 2 {
            return op(3, i, end, len, count);
        }
    }
    if c == 62 {
        let mut start = i + 1;
        if space(at(b, start)) {
            start += 1;
        }
        return op(7, start, len, len, 0);
    }
    if c == 60 {
        return op(10, i, len, len, 0);
    }
    item(b, len, i, c)
}

fn item(b: u32, len: u32, i: u32, c: u32) -> Op {
    let mut marker = i;
    let mut kind = 8u32;
    if digit(c) {
        kind = 9;
        while digit(at(b, marker)) {
            marker += 1;
        }
    }
    let m = at(b, marker);
    if (kind == 8 && (m == 45 || m == 43 || m == 42))
        || (kind == 9 && marker - i < 10 && (m == 41 || m == 46))
    {
        let after = marker + 1;
        if after == len || space(at(b, after)) {
            let mut start = skip(b, after);
            if start > after + 4 {
                start = after + 1;
            }
            return op(kind, start, len, marker, m);
        }
    }
    op(1, i, len, len, 0)
}

fn punctuation(c: u32) -> bool {
    (c > 32 && c < 48) || (c > 57 && c < 65) || (c > 90 && c < 97) || (c > 122 && c < 127)
}

fn special(c: u32) -> bool {
    c == 0
        || c == 92
        || c == 96
        || c == 42
        || c == 95
        || c == 60
        || c == 91
        || c == 33
        || c == 38
        || c == 10
        || space(c)
}

// 0 escaped text, 1 hard break, 2 code span, 3 emphasis delimiter,
// 4 angle construct, 5 link, 6 image, 7 possible entity, 8 soft break.
// next points beyond the consumed bytes, arg carries delimiter or target.
pub fn inline(b: u32, i: u32) -> Op {
    let c = at(b, i);
    let after = i + 1;
    let d = at(b, after);
    if c == 92 {
        if punctuation(d) {
            return op(0, after, after + 1, after + 1, 0);
        }
        if d == 10 {
            return op(1, i, i, skip(b, after + 1), 0);
        }
    }
    if c == 10 {
        return op(8, i, i, skip(b, after), 0);
    }
    if space(c) {
        let stop = skip(b, i);
        if at(b, stop) == 10 {
            if run(b, i, 32) > i + 1 {
                return op(1, i, i, skip(b, stop + 1), 0);
            }
            return op(8, i, i, skip(b, stop + 1), 0);
        }
        return op(0, i, stop, stop, 0);
    }
    span(b, i, c, after, d)
}

fn span(b: u32, i: u32, c: u32, after: u32, d: u32) -> Op {
    if c == 42 || c == 95 {
        let j = run(b, i, c);
        return op(3, i, j, j, c);
    }
    if c == 96 {
        let start = run(b, i, c);
        let stop = code_end(b, i, start);
        if stop > start {
            return op(2, start, stop - (start - i), stop, 0);
        }
        return op(0, i, start, start, 0);
    }
    angle(b, i, c, after, d)
}

// Only an equal-length backtick run closes a code span. The same rule
// shields closing brackets inside the span while looking for a label.
fn code_end(b: u32, i: u32, start: u32) -> u32 {
    let mut j = start;
    while at(b, j) != 0 {
        if at(b, j) == 96 {
            let stop = run(b, j, 96);
            if stop - j == start - i {
                return stop;
            }
            j = stop;
        } else {
            j += 1;
        }
    }
    start
}

fn angle_end(b: u32, start: u32, escapes: bool) -> u32 {
    let mut j = start;
    while at(b, j) != 0 {
        let x = at(b, j);
        if x == 60 {
            break;
        }
        if x == 62 {
            return j + 1;
        }
        if escapes && x == 92 {
            j += 1;
        }
        j += 1;
    }
    start
}

fn angle(b: u32, i: u32, c: u32, after: u32, d: u32) -> Op {
    if c == 60 {
        let tag = super::tag_end(b + after, super::load_word(1));
        if tag != 0 {
            return op(4, after, tag - b - 1, tag - b, 0);
        }
        let stop = angle_end(b, after, false);
        if stop > after {
            return op(4, after, stop - 1, stop, 0);
        }
    }
    if c == 38 {
        let mut j = after;
        while at(b, j) != 0 {
            let x = at(b, j);
            if x == 59 {
                return op(7, i, j + 1, j + 1, 0);
            }
            if space(x) || x == 38 || x == 60 || j - i > 32 {
                break;
            }
            j += 1;
        }
    }
    bracket(b, i, c, after, d)
}

fn bracket(b: u32, i: u32, c: u32, after: u32, d: u32) -> Op {
    if c == 91 || (c == 33 && d == 91) {
        let mut start = after;
        let mut kind = 5u32;
        if c == 33 {
            start += 1;
            kind = 6;
        }
        let mut j = start;
        let mut depth = 1u32;
        while at(b, j) != 0 {
            let x = at(b, j);
            if x == 96 {
                j = code_end(b, j, run(b, j, 96));
                continue;
            }
            if x == 60 {
                j = angle_end(b, j + 1, false);
                continue;
            }
            if x == 91 {
                depth += 1;
            }
            if x == 93 {
                depth -= 1;
                if depth == 0 {
                    let target = j + 1;
                    if at(b, target) == 40 {
                        let mut k = target + 1;
                        if at(b, k) == 60 {
                            let stop = angle_end(b, k + 1, true);
                            if stop == k + 1 {
                                return op(kind, start, j, target, 0);
                            }
                            k = stop;
                        }
                        depth = 1;
                        while at(b, k) != 0 {
                            let y = at(b, k);
                            if y == 40 {
                                depth += 1;
                            }
                            if y == 41 {
                                depth -= 1;
                                if depth == 0 {
                                    return op(kind, start, j, k + 1, target + 1);
                                }
                            }
                            if y == 92 {
                                k += 1;
                            }
                            k += 1;
                        }
                    }
                    return op(kind, start, j, target, 0);
                }
            }
            if x == 92 {
                j += 1;
            }
            j += 1;
        }
    }
    let mut next = after;
    while !special(at(b, next)) {
        next += 1;
    }
    op(0, i, next, next, 0)
}
