// The only host capabilities are bounded word storage and UTF-8 literal copying.
unsafe extern "Rust" {
    safe fn load_word(address: u32) -> u32;
    safe fn store_word(address: u32, value: u32);
    safe fn literal(address: u32, text: &str) -> u32;
}

fn emit(s: &str) {
    if get(0) > 1999900 {
        panic!("output limit");
    }
    store_word(0, literal(load_word(0), s));
}

fn push(b: u32) {
    let i = load_word(0);
    if i >= 2000000 {
        panic!("output limit");
    }
    store_word(i, b);
    store_word(0, i + 1);
}

#[path = "../renderer.rs"]
mod syntax;

// Word arena. 0..31 are cursors, input starts at 32, the normalized copy
// at 33000, references at 100000, nested scratch at 150000, UTF-8 output
// at 1200000, and the immutable entity dictionary at 2000000.
fn alloc(n: u32) -> u32 {
    let p = load_word(3);
    if p + n > 1100000 {
        panic!("scratch exhausted");
    }
    store_word(3, p + n);
    p
}
fn get(i: u32) -> u32 {
    load_word(i)
}
fn ws(c: u32) -> bool {
    c == 32 || c == 9 || c == 10
}
fn skip(mut i: u32, e: u32) -> u32 {
    while i < e && ws(get(i)) {
        i += 1;
    }
    i
}
fn trim(s: u32, mut e: u32) -> u32 {
    while e > s && ws(get(e - 1)) {
        e -= 1;
    }
    e
}
fn lower(c: u32) -> u32 {
    if c >= 65 && c <= 90 { c + 32 } else { c }
}
fn letter(c: u32) -> bool {
    let k = lower(c);
    k >= 97 && k <= 122
}
fn digit(c: u32) -> bool {
    c >= 48 && c <= 57
}
fn punctuation(c: u32) -> bool {
    c > 32 && c < 127 && !letter(c) && !digit(c)
}
fn raw(mut i: u32, e: u32) {
    while i < e {
        push(get(i));
        i += 1;
    }
}
fn hex(c: u32) -> u32 {
    if c < 10 { 48 + c } else { 55 + c }
}
fn unhex(c: u32) -> u32 {
    if digit(c) {
        return c - 48;
    }
    let k = lower(c);
    if k >= 97 && k <= 102 {
        return k - 87;
    }
    16
}
fn encode(c: u32, url: bool) {
    if url
        && (c < 33
            || c >= 127
            || c == 34
            || c == 60
            || c == 62
            || c == 91
            || c == 92
            || c == 93
            || c == 96
            || c == 123
            || c == 124
            || c == 125)
    {
        push(37);
        push(hex(c / 16));
        push(hex(c % 16));
        return;
    }
    match c {
        38 => emit("&amp;"),
        34 => emit("&quot;"),
        60 => emit("&lt;"),
        62 => emit("&gt;"),
        _ => push(c),
    }
}
fn escaped(mut i: u32, e: u32) {
    while i < e {
        encode(get(i), false);
        i += 1;
    }
}
fn unicode(mut n: u32, url: bool) {
    if n == 0 || n > 1114111 || (n >= 55296 && n <= 57343) {
        n = 65533;
    }
    if n < 128 {
        encode(n, url);
        return;
    }
    if n < 2048 {
        encode(192 + n / 64, url);
    } else {
        if n < 65536 {
            encode(224 + n / 4096, url);
        } else {
            encode(240 + n / 262144, url);
            encode(128 + n / 4096 % 64, url);
        }
        encode(128 + n / 64 % 64, url);
    }
    encode(128 + n % 64, url);
}
fn numeric(mut i: u32, e: u32, url: bool) -> bool {
    let mut base = 10u32;
    let mut cap = 7u32;
    if lower(get(i)) == 120 {
        base = 16;
        cap = 6;
        i += 1;
    }
    if i >= e || e - i > cap {
        return false;
    }
    let mut n = 0u32;
    while i < e {
        let v = unhex(get(i));
        if v >= base {
            return false;
        }
        n = n * base + v;
        i += 1;
    }
    unicode(n, url);
    true
}
fn compare(a: u32, b: u32, s: u32, e: u32) -> u32 {
    let mut i = a;
    let mut j = s;
    while i < b && j < e {
        if get(i) < get(j) {
            return 1;
        }
        if get(i) > get(j) {
            return 2;
        }
        i += 1;
        j += 1;
    }
    if i < b {
        return 2;
    }
    if j < e {
        return 1;
    }
    0
}
fn entity(i: u32, e: u32, url: bool) -> bool {
    if get(i) == 35 {
        return numeric(i + 1, e, url);
    }
    let mut l = 0u32;
    let mut h = 2125u32;
    while l < h {
        let mid = (l + h) / 2;
        let offset = 2000000 + mid * 2;
        let start = 2004250 + get(offset) + 256 * get(offset + 1);
        let end = start + 2 + get(start);
        let cmp = compare(i, e, start + 2, end);
        if cmp == 0 {
            let mut p = end;
            while p < end + get(start + 1) {
                encode(get(p), url);
                p += 1;
            }
            return true;
        }
        if cmp == 1 {
            h = mid;
        } else {
            l = mid + 1;
        }
    }
    false
}
fn attribute(mut i: u32, e: u32, url: bool) {
    while i < e {
        let c = get(i);
        if c == 92 && i + 1 < e && punctuation(get(i + 1)) {
            i += 1;
        }
        if c == 38 {
            let mut j = i + 1;
            while j < e && j - i < 34 && get(j) != 59 {
                j += 1;
            }
            if j < e && get(j) == 59 && entity(i + 1, j, url) {
                i = j + 1;
                continue;
            }
        }
        encode(get(i), url);
        i += 1;
    }
}

// Sorted Unicode tables in the dictionary. Use the preceding range
// boundary for categories, and require an exact code point for case folds.
fn half(p: u32) -> u32 {
    get(p) + 256 * get(p + 1)
}
fn triple(p: u32) -> u32 {
    half(p) + 65536 * get(p + 2)
}
fn find(code: u32, base: u32, width: u32, mut hi: u32) -> u32 {
    let mut lo = 0u32;
    while lo < hi {
        let mid = (lo + hi) / 2;
        if triple(base + width * mid) <= code {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo == 0 {
        return 0;
    }
    base + width * (lo - 1)
}
fn size(c: u32) -> u32 {
    if c < 128 {
        return 1;
    }
    if c < 224 {
        return 2;
    }
    if c < 240 {
        return 3;
    }
    4
}
fn scalar(i: u32) -> u32 {
    let c = get(i);
    if c < 128 {
        return c;
    }
    let mut n = c % 32;
    if c >= 224 {
        n = c % 16;
    }
    if c >= 240 {
        n = c % 8;
    }
    let mut j = i + 1;
    while j < i + size(c) {
        n = n * 64 + get(j) % 64;
        j += 1;
    }
    n
}
fn category(mut i: u32) -> u32 {
    if get(i) < 128 {
        return get(i);
    }
    while get(i) >= 128 && get(i) < 192 {
        i -= 1;
    }
    get(find(scalar(i), 2028724, 4, half(2028720)) + 3)
}
fn folded(mut i: u32, e: u32, mut dest: u32) -> u32 {
    let base = 2028724 + 4 * half(2028720);
    i = skip(i, e);
    while i < e {
        let c = get(i);
        if ws(c) {
            i = skip(i, e);
            if i == e {
                break;
            }
            store_word(dest, 32);
            dest += 1;
        } else if c < 128 {
            store_word(dest, lower(c));
            dest += 1;
            i += 1;
        } else {
            let k = scalar(i);
            let p = find(k, base, 16, half(2028722));
            if p != 0 && triple(p) == k {
                dest = copy(dest, p + 4, p + 4 + get(p + 3));
            } else {
                dest = copy(dest, i, i + size(c));
            }
            i += size(c);
        }
    }
    dest
}
// Reference definitions survive nested scratch reuse. Keep the first
// matching definition and resolve forward links during the second pass.
fn lookup(s: u32, e: u32) -> u32 {
    let mut p = 100000u32;
    if p == get(2) || e - s > 3996 {
        return 0;
    }
    let base = alloc((e - s) * 4);
    let end = folded(s, e, base);
    store_word(3, base);
    while p < get(2) {
        if compare(base, end, get(p), get(p + 1)) == 0 {
            return p + 2;
        }
        p += 4;
    }
    0
}
fn label_end(mut j: u32, e: u32) -> u32 {
    let start = j;
    while j < e && j - start <= 3996 {
        if get(j) == 91 {
            return e;
        }
        if get(j) == 93 {
            return j;
        }
        if get(j) == 92 && j + 1 < e {
            j += 1;
        }
        if get(j) == 10 && j + 1 < e && get(j + 1) == 10 {
            return e;
        }
        j += 1;
    }
    e
}
fn quote_char(c: u32) -> bool {
    c == 34 || c == 39 || c == 40
}
fn def_stop(target: u32, e: u32) -> u32 {
    let first = line(target, e);
    let mut stop = first;
    let mut ok = destination(target, first, 8);
    let next = skip(first + 1, e);
    if !ok || (get(10) == 0 && next < e && quote_char(get(next))) {
        let mut k = first + 1;
        while k < e {
            let end = line(k, e);
            if skip(k, end) == end {
                break;
            }
            if destination(target, end, 8) {
                stop = end;
                ok = true;
                break;
            }
            k = end + 1;
        }
    }
    if !ok {
        return 0;
    }
    stop
}
fn definition(s: u32, e: u32, save: bool) -> u32 {
    if get(s) != 91 {
        return 0;
    }
    let j = label_end(s + 1, e);
    if j + 1 >= e || skip(s + 1, j) == j || get(j + 1) != 58 {
        return 0;
    }
    let target = skip(j + 2, e);
    if target >= e || line(j + 2, e) < target && line(line(j + 2, e) + 1, e) < target {
        return 0;
    }
    let stop = def_stop(target, e);
    if stop == 0 {
        return 0;
    }
    if save {
        let p = get(2);
        let base = get(5);
        if p + 4 > 150000 || base + 4 * (stop - s) >= 1200000 {
            panic!("reference limit");
        }
        let end = folded(s + 1, j, base);
        let limit = copy(end, target, stop);
        store_word(5, limit);
        store_word(p, base);
        store_word(p + 1, end);
        store_word(p + 2, end);
        store_word(p + 3, limit);
        store_word(2, p + 4);
    }
    stop + 1
}
fn code(mut i: u32, mut e: u32) {
    let mut k = i;
    while k < e && (get(k) == 32 || get(k) == 10) {
        k += 1;
    }
    if k < e && (get(i) == 32 || get(i) == 10) && (get(e - 1) == 32 || get(e - 1) == 10) {
        i += 1;
        e -= 1;
    }
    emit("<code>");
    while i < e {
        if get(i) == 10 {
            push(32);
        } else {
            encode(get(i), false);
        }
        i += 1;
    }
    emit("</code>");
}

// One linked stack per inline range. A pair consumes the right edge of
// an opener and the left edge of a closer. Marks store where to emit tags.
fn flank(c: u32, other: u32) -> bool {
    if ws(c) {
        return false;
    }
    !punctuation(c) || ws(other) || punctuation(other)
}
fn delimiter(s: u32, e: u32, i: u32, j: u32, marks: u32, top: u32) -> u32 {
    let mut before = 32u32;
    let mut after = 32u32;
    if i > s {
        before = category(i - 1);
    }
    if j < e {
        after = category(j);
    }
    let left = flank(after, before);
    let right = flank(before, after);
    let star = get(i) == 42;
    let opens = left && (star || !right || punctuation(before));
    let closes = right && (star || !left || punctuation(after));
    pair(s, i, j, marks, top, opens, closes)
}
fn pair(s: u32, i: u32, j: u32, marks: u32, mut top: u32, opens: bool, closes: bool) -> u32 {
    let mut cur = i;
    let mut p = top;
    while closes && p != 0 && cur < j {
        let start = get(p + 1);
        let count = get(p + 2);
        let original = get(p + 3);
        let len = j - i;
        let odd = (opens || get(p + 4) != 0)
            && (len + original) % 3 == 0
            && (len % 3 != 0 || original % 3 != 0);
        if get(start) != get(i) || odd {
            p = get(p);
            continue;
        }
        let mut n = 1u32;
        if j - cur >= 2 && count >= 2 {
            n = 2;
        }
        store_word(marks + start + count - n - s, n);
        store_word(marks + cur - s, n + 2);
        cur += n;
        store_word(p + 2, count - n);
        if count == n {
            p = get(p);
        }
        top = p;
    }
    if opens && cur < j {
        let slot = alloc(5);
        store_word(slot, top);
        store_word(slot + 1, cur);
        store_word(slot + 2, j - cur);
        store_word(slot + 3, j - i);
        if closes {
            store_word(slot + 4, 1);
        } else {
            store_word(slot + 4, 0);
        }
        return slot;
    }
    top
}
fn emphasis(mut a: u32, b: u32, marks: u32, s: u32, plain: bool) {
    while a < b {
        let m = get(marks + a - s);
        if m == 0 {
            push(get(a));
        } else if !plain {
            match m {
                1 => emit("<em>"),
                2 => emit("<strong>"),
                3 => emit("</em>"),
                _ => emit("</strong>"),
            }
        }
        if m == 2 || m == 4 {
            a += 2;
        } else {
            a += 1;
        }
    }
}

fn auto(i: u32, e: u32, plain: bool) -> bool {
    let mut j = i;
    let mut email = false;
    let mut scheme = false;
    while j < e {
        let c = get(j);
        if ws(c) {
            return false;
        }
        if c == 92 && !scheme {
            return false;
        }
        if c == 64 && !scheme {
            if email || j == i || j + 1 == e {
                return false;
            }
            email = true;
        }
        if c == 58 && j - i >= 2 && j - i <= 32 && letter(get(i)) {
            scheme = true;
        }
        j += 1;
    }
    if !email && !scheme {
        return false;
    }
    if !plain {
        emit("<a href=\"");
        if email && !scheme {
            emit("mailto:");
        }
        let mut k = i;
        while k < e {
            encode(get(k), true);
            k += 1;
        }
        emit("\">");
    }
    escaped(i, e);
    if !plain {
        emit("</a>");
    }
    true
}

fn attr_name(c: u32) -> bool {
    letter(c) || c == 95 || c == 58
}
fn attr_value(mut i: u32, b: u32) -> u32 {
    if i >= b {
        return 0;
    }
    let q = get(i);
    if q == 34 || q == 39 {
        i += 1;
        while i < b && get(i) != q {
            i += 1;
        }
        if i == b {
            return 0;
        }
        return i + 1;
    }
    let a = i;
    while i < b && !ws(get(i)) && get(i) != 62 {
        let c = get(i);
        if c == 34 || c == 39 || c == 61 || c == 60 || c == 96 {
            return 0;
        }
        i += 1;
    }
    if i == a {
        return 0;
    }
    i
}
fn name_char(c: u32) -> bool {
    attr_name(c) || digit(c) || c == 45 || c == 46
}
fn tag_end(mut i: u32, b: u32) -> u32 {
    let close = i < b && get(i) == 47;
    if close {
        i += 1;
    }
    if i >= b || !letter(get(i)) {
        return 0;
    }
    while i < b && (letter(get(i)) || digit(get(i)) || get(i) == 45) {
        i += 1;
    }
    while i < b {
        let p = skip(i, b);
        if p >= b {
            return 0;
        }
        if get(p) == 62 {
            return p + 1;
        }
        if close {
            return 0;
        }
        if starts(p, b, "/>") {
            return p + 2;
        }
        if p == i || !attr_name(get(p)) {
            return 0;
        }
        i = p + 1;
        while i < b {
            let c = get(i);
            if !name_char(c) {
                break;
            }
            i += 1;
        }
        let j = skip(i, b);
        if j < b && get(j) == 61 {
            i = attr_value(skip(j + 1, b), b);
            if i == 0 {
                return 0;
            }
        }
    }
    0
}
fn angle(i: u32, e: u32, b: u32, plain: bool) -> u32 {
    if auto(i, e, plain) {
        return e + 1;
    }
    let mut end = tag_end(i, b);
    if starts(i, b, "![cdata[") {
        let mut j = i + 8;
        while j < b && !starts(j, b, "]]>") {
            j += 1;
        }
        if j < b {
            end = j + 3;
        }
    } else if get(i) == 33 || get(i) == 63 {
        end = e + 1;
    }
    if end == 0 {
        emit("&lt;");
        return i;
    }
    if !plain {
        raw(i - 1, end);
    }
    end
}
// Parse link destinations and optional titles into a four-word temporary.
fn destination(mut i: u32, mut e: u32, t: u32) -> bool {
    i = skip(i, e);
    e = trim(i, e);
    let mut j = i;
    if i < e && get(i) == 60 {
        i += 1;
        j = i;
        while j < e && get(j) != 62 && get(j) != 10 {
            j += 1;
        }
        if j >= e || get(j) != 62 {
            return false;
        }
        store_word(t + 1, j);
        j += 1;
    } else {
        while j < e && !ws(get(j)) {
            if get(j) == 60 || get(j) == 62 {
                return false;
            }
            j += 1;
        }
        store_word(t + 1, j);
    }
    store_word(t, i);
    store_word(t + 2, 0);
    if j == e {
        return true;
    }
    if !ws(get(j)) {
        return false;
    }
    j = skip(j, e);
    if j == e {
        return true;
    }
    let mut q = get(j);
    if q == 40 {
        q = 41;
    } else if q != 34 && q != 39 {
        return false;
    }
    if e <= j + 1 || get(e - 1) != q {
        return false;
    }
    let mut p = j + 1;
    while p < e - 1 {
        if get(p) == q {
            return false;
        }
        if get(p) == 92 {
            p += 1;
        }
        p += 1;
    }
    store_word(t + 2, j + 1);
    store_word(t + 3, e - 1);
    true
}
fn link_target(start: u32, end: u32, arg: u32, mut next: u32, e: u32, t: u32) -> u32 {
    if arg != 0 && destination(arg, next - 1, t) {
        return next;
    }
    let mut a = start;
    let mut b = end;
    next = end + 1;
    if next < e && get(next) == 91 {
        let j = label_end(next + 1, e);
        if j < e && get(j) == 93 {
            if j > next + 1 {
                a = next + 1;
                b = j;
            }
            next = j + 1;
        }
    }
    let r = lookup(a, b);
    if r != 0 && destination(get(r), get(r + 1), t) {
        return next;
    }
    0
}
fn title(t: u32) {
    if get(t + 2) != 0 && get(t + 2) < get(t + 3) {
        emit(" title=\"");
        attribute(get(t + 2), get(t + 3), false);
        push(34);
    }
}
fn link(a: u32, b: u32, t: u32, image: bool, depth: u32, plain: bool) {
    if plain {
        spans(a, b, depth + 1, true);
        return;
    }
    if image {
        emit("<img src=\"");
    } else {
        emit("<a href=\"");
    }
    attribute(get(t), get(t + 1), true);
    push(34);
    if image {
        emit(" alt=\"");
        spans(a, b, depth + 1, true);
        push(34);
        title(t);
        emit(" />");
    } else {
        title(t);
        push(62);
        spans(a, b, depth + 1, false);
        emit("</a>");
    }
}

fn nested(mut i: u32, e: u32, t: u32) -> bool {
    let start = i;
    while i < e {
        store_word(1, e);
        let op = syntax::inline(start, i - start);
        if op.kind == 5 {
            let mut arg = op.arg;
            if arg != 0 {
                arg += start;
            }
            if link_target(start + op.start, start + op.end, arg, start + op.next, e, t) != 0 {
                return true;
            }
            i += 1;
        } else {
            i = start + op.next;
        }
    }
    false
}
fn spans(s: u32, e: u32, depth: u32, plain: bool) {
    if depth >= 24 {
        escaped(s, e);
        return;
    }
    let mark = get(3);
    let marks = alloc(e - s);
    let t = alloc(4);
    let mut i = s;
    while i < e {
        store_word(marks + i - s, 0);
        i += 1;
    }
    let mut pass = 0u32;
    while pass < 2 {
        let mut top = 0u32;
        i = s;
        while i < e {
            store_word(1, e);
            let op = syntax::inline(s, i - s);
            let a = s + op.start;
            let b = s + op.end;
            let mut next = s + op.next;
            if op.kind == 5 || op.kind == 6 {
                let mut arg = op.arg;
                if arg != 0 {
                    arg += s;
                }
                let mut stop = 0u32;
                if op.kind == 6 || !nested(a, b, t) {
                    stop = link_target(a, b, arg, next, e, t);
                }
                if stop == 0 {
                    if pass == 1 {
                        raw(i, a);
                    }
                    next = a;
                } else {
                    if pass == 1 {
                        link(a, b, t, op.kind == 6, depth, plain);
                    }
                    next = stop;
                }
            } else if op.kind == 3 {
                if pass == 0 {
                    top = delimiter(s, e, a, b, marks, top);
                } else {
                    emphasis(a, b, marks, s, plain);
                }
            } else if op.kind == 4 {
                let prev = get(0);
                next = angle(a, b, e, plain);
                if pass == 0 {
                    store_word(0, prev);
                }
            } else if pass == 1 {
                match op.kind {
                    0 => escaped(a, b),
                    1 => {
                        if plain {
                            push(10);
                        } else {
                            emit("<br />\n");
                        }
                    }
                    2 => {
                        if plain {
                            escaped(a, b);
                        } else {
                            code(a, b);
                        }
                    }

                    7 => {
                        if !entity(a + 1, b - 1, false) {
                            escaped(a, b);
                        }
                    }
                    _ => push(10),
                }
            }
            i = next;
        }
        pass += 1;
    }
    store_word(3, mark);
}

// A block cursor always advances over complete lines. Buffer only the
// children of the container being opened. Release them on return.
fn line(mut s: u32, e: u32) -> u32 {
    while s < e && get(s) != 10 {
        s += 1;
    }
    s
}
fn classify(s: u32, b: u32) -> syntax::Op {
    store_word(1, b);
    syntax::block(s, b - s)
}
fn copy(mut dest: u32, mut start: u32, e: u32) -> u32 {
    while start < e {
        store_word(dest, get(start));
        dest += 1;
        start += 1;
    }
    dest
}
fn heading(level: u32, s: u32, e: u32) {
    emit("<h");
    push(48 + level);
    push(62);
    spans(s, e, 0, false);
    emit("</h");
    push(48 + level);
    emit(">\n");
}
fn paragraph(s: u32, e: u32, tight: bool, has_next: bool) {
    if s == 0 {
        return;
    }
    if !tight {
        emit("<p>");
    }
    spans(s, trim(s, e), 0, false);
    if !tight {
        emit("</p>\n");
    } else if has_next {
        push(10);
    }
}
fn pre(mut s: u32, e: u32, i: u32, b: u32, indent: u32, c: u32) -> u32 {
    emit("<pre><code");
    let info = skip(i, b);
    let mut end = info;
    while end < b && !ws(get(end)) {
        end += 1;
    }
    if end > info {
        emit(" class=\"language-");
        attribute(info, end, false);
        push(34);
    }
    push(62);
    while s < e {
        let j = line(s, e);
        let a = skip(s, j);
        let mut k = a;
        while k < j && get(k) == c {
            k += 1;
        }
        if a - s <= 3 && k - a >= get(6) && skip(k, j) == j {
            s = j + 1;
            break;
        }
        let mut begin = s;
        while begin < j && begin - s < indent && get(begin) == 32 {
            begin += 1;
        }
        escaped(begin, j);
        push(10);
        s = j + 1;
    }
    emit("</code></pre>\n");
    s
}
fn indented(mut i: u32, e: u32) -> u32 {
    emit("<pre><code>");
    let mut last = get(0);
    while i < e {
        let j = line(i, e);
        let op = classify(i, j);
        if op.kind == 6 {
            escaped(i + op.start, j);
            push(10);
            last = get(0);
        } else if op.kind == 0 {
            if j - i > 4 {
                raw(i + 4, j);
            }
            push(10);
        } else {
            break;
        }
        i = j + 1;
    }
    store_word(0, last);
    emit("</code></pre>\n");
    i
}
fn starts(i: u32, e: u32, pat: &str) -> bool {
    let end = literal(16, pat);
    if i + end - 16 > e {
        return false;
    }
    let mut k = 16u32;
    while k < end {
        if lower(get(i + k - 16)) != get(k) {
            return false;
        }
        k += 1;
    }
    true
}
fn html_kind(i: u32, b: u32, interrupt: bool) -> u32 {
    if starts(i, b, "<!--") {
        return 1;
    }
    if starts(i, b, "<?") {
        return 2;
    }
    if starts(i, b, "<![cdata[") {
        return 3;
    }
    if starts(i, b, "<!") {
        return 4;
    }
    if starts(i, b, "<script") {
        return 5;
    }
    if starts(i, b, "<pre") {
        return 6;
    }
    if starts(i, b, "<style") {
        return 7;
    }
    if starts(i, b, "<textarea") {
        return 8;
    }
    tag_kind(i, b, interrupt)
}
fn block_tag(p: u32, b: u32) -> bool {
    let mut stop = p;
    while stop < b && !ws(get(stop)) && get(stop) != 62 && get(stop) != 47 {
        stop += 1;
    }
    if stop < b && get(stop) == 47 && !starts(stop, b, "/>") {
        return false;
    }
    // CommonMark HTML block type 6, ASCII case-insensitive whole tag name.
    let base = alloc(512);
    let end = literal(
        base,
        "address article aside base basefont blockquote body caption center col colgroup dd details dialog dir div dl dt fieldset figcaption figure footer form frame frameset h1 h2 h3 h4 h5 h6 head header hr html iframe legend li link main menu menuitem nav noframes ol optgroup option p param search section summary table tbody td tfoot th thead title tr track ul ",
    );
    store_word(3, base);
    let mut i = base;
    while i < end {
        let mut k = 0;
        while i + k < end && get(i + k) != 32 {
            k += 1;
        }
        if stop - p == k {
            let mut j = 0;
            while j < k && lower(get(p + j)) == get(i + j) {
                j += 1;
            }
            if j == k {
                return true;
            }
        }
        i += k + 1;
    }
    false
}
fn tag_kind(i: u32, b: u32, interrupt: bool) -> u32 {
    let mut p = i + 1;
    if p < b && get(p) == 47 {
        p += 1;
    }
    if p >= b || !letter(get(p)) {
        return 0;
    }
    if block_tag(p, b) {
        return 9;
    }
    if interrupt
        || get(i + 1) == 47
            && (starts(p, b, "pre")
                || starts(p, b, "script")
                || starts(p, b, "textarea")
                || starts(p, b, "style"))
    {
        return 0;
    }
    let j = tag_end(i + 1, b);
    if j != 0 && skip(j, b) == b {
        return 9;
    }
    0
}
fn terminates(i: u32, b: u32, k: u32) -> bool {
    match k {
        1 => starts(i, b, "-->"),
        2 => starts(i, b, "?>"),
        3 => starts(i, b, "]]>"),
        4 => get(i) == 62,
        5 => starts(i, b, "</script>"),
        6 => starts(i, b, "</pre>"),
        7 => starts(i, b, "</style>"),
        _ => starts(i, b, "</textarea>"),
    }
}
fn html(mut s: u32, e: u32, k: u32) -> u32 {
    while s < e {
        let b = line(s, e);
        if k == 9 && skip(s, b) == b {
            break;
        }
        raw(s, b);
        push(10);
        if k != 9 {
            let mut i = s;
            while i < b {
                if terminates(i, b, k) {
                    return b + 1;
                }
                i += 1;
            }
        }
        s = b + 1;
    }
    s
}
fn quote(mut i: u32, e: u32, depth: u32) -> u32 {
    let base = alloc(2 * (e - i) + 4);
    let mut dest = base;
    let mut lazy = false;
    while i < e {
        let j = line(i, e);
        let op = classify(i, j);
        let mut a = i;
        if op.kind == 7 {
            a += op.start;
            let child = classify(a, j);
            lazy = child.kind == 1 || child.kind == 7 || child.kind == 8 || child.kind == 9;
        } else if lazy && op.kind == 4 && op.arg == 61 {
            a += op.start;
            // A lazy continuation cannot introduce a setext heading.
            // Escape its leading marker in the buffered paragraph.
            store_word(dest, 92);
            dest += 1;
        } else if !lazy || (op.kind != 1 && op.kind != 6) {
            break;
        }
        dest = copy(dest, a, j);
        store_word(dest, 10);
        dest += 1;
        i = j + 1;
    }
    emit("<blockquote>\n");
    blocks(base, dest, depth + 1, false);
    emit("</blockquote>\n");
    store_word(3, base);
    i
}
fn bullet(op_kind: u32, arg: u32, count: u32) -> bool {
    op_kind == 8 || op_kind == 9 || (op_kind == 4 && arg == 45 && count == 1)
}
fn open_list(i: u32, e: u32, kind: u32) {
    if kind == 9 {
        let a = skip(i, e);
        let mut j = a;
        while j < e && digit(get(j)) {
            j += 1;
        }
        let mut start = a;
        while start + 1 < j && get(start) == 48 {
            start += 1;
        }
        emit("<ol");
        if j - start != 1 || get(start) != 49 {
            emit(" start=\"");
            raw(start, j);
            push(34);
        }
        emit(">\n");
    } else {
        emit("<ul>\n");
    }
}
fn list(mut i: u32, e: u32, depth: u32, kind: u32, marker: u32) -> u32 {
    let base = alloc(e - i + 4);
    let mut dest = base;
    let mut loose = false;
    open_list(i, e, kind);
    loop {
        let b = line(i, e);
        let op = classify(i, b);
        if !bullet(op.kind, op.arg, op.next) || op.arg != marker {
            break;
        }
        let mut w = op.start;
        let mut a = i + w;
        if op.kind == 4 {
            a = b;
            w = op.start + 2;
        } else if a == b {
            w = op.next + 2;
        }
        let head = dest;
        dest += 1;
        dest = copy(dest, a, b);
        store_word(dest, 10);
        dest += 1;
        let first = classify(a, b);
        let mut fenced = first.kind == 5;
        let mut nested_width = 0;
        let mut blank = false;
        i = b + 1;
        while i < e {
            let end = line(i, e);
            let child = classify(i, end);
            let lead = skip(i, end);
            if child.kind == 0 {
                if a == b && dest == head + 2 && end + 1 < e {
                    let sib = classify(end + 1, line(end + 1, e));
                    if sib.arg == marker {
                        loose = true;
                        i = end + 1;
                    }
                    break;
                }
                blank = true;
                store_word(dest, 10);
                dest += 1;
            } else if lead - i >= w || (!blank && (child.kind == 1 || child.kind == 6)) {
                let was_blank = blank;
                blank = false;
                let mut p = i;
                if lead - i >= w {
                    p = i + w;
                }
                let inner = classify(p, end);
                if was_blank && !fenced && (nested_width == 0 || lead < p + nested_width) {
                    loose = true;
                }
                if inner.kind == 8 || inner.kind == 9 {
                    nested_width = inner.start;
                }
                if inner.kind == 5 {
                    fenced = !fenced;
                }
                dest = copy(dest, p, end);
                store_word(dest, 10);
                dest += 1;
            } else {
                if blank && bullet(child.kind, child.arg, child.next) && child.arg == marker {
                    loose = true;
                }
                break;
            }
            i = end + 1;
        }
        while dest > head + 2 && get(dest - 2) == 10 {
            dest -= 1;
        }
        store_word(head, dest);
        if i >= e {
            break;
        }
    }
    emit_items(base, dest, loose, depth);
    if kind == 9 {
        emit("</ol>\n");
    } else {
        emit("</ul>\n");
    }
    store_word(3, base);
    i
}
fn item_block(mut a: u32, stop: u32) -> bool {
    while a < stop {
        let b = line(a, stop);
        let child = classify(a, b);
        if child.kind == 0 {
            a = b + 1;
            continue;
        }
        if child.kind == 10 {
            return html_kind(a + child.start, b, false) != 0;
        }
        if child.kind != 1 {
            return true;
        }
        if b + 1 < stop {
            let next = classify(b + 1, line(b + 1, stop));
            return next.kind == 4;
        }
        return false;
    }
    false
}
fn emit_items(mut p: u32, dest: u32, loose: bool, depth: u32) {
    while p < dest {
        let stop = get(p);
        emit("<li>");
        let a = skip(p + 1, stop);
        if a < stop {
            if loose || item_block(p + 1, stop) {
                push(10);
            }
            blocks(p + 1, stop, depth + 1, !loose);
        }
        emit("</li>\n");
        p = stop;
    }
}
fn blocks(mut i: u32, e: u32, depth: u32, tight: bool) {
    if depth >= 24 {
        escaped(i, e);
        return;
    }
    let mut para = 0u32;
    while i < e {
        let b = line(i, e);
        let op = classify(i, b);
        let a = i + op.start;
        let mut k = op.kind;
        let mut raw_kind = 0u32;
        if k == 10 {
            raw_kind = html_kind(a, b, para != 0);
            if raw_kind == 0 {
                k = 1;
            }
        }
        if k == 4 && para != 0 {
            let mut level = 2u32;
            if op.arg == 61 {
                level = 1;
            }
            heading(level, para, trim(para, i));
            para = 0;
            i = b + 1;
            continue;
        }
        if k == 4 {
            if op.arg == 61 || op.next == 2 {
                k = 1;
            } else if op.next == 1 {
                k = 8;
            } else {
                k = 3;
            }
        }
        if k == 9 && para != 0 {
            let pos = skip(i, b);
            if op.next + i != pos + 1 || get(pos) != 49 {
                k = 1;
            }
        }
        if k == 1 || (para != 0 && (k == 6 || ((k == 8 || k == 9) && a == b))) {
            if para == 0 {
                let start = skip(i, b);
                let stop = definition(start, e, get(4) == 1);
                if stop != 0 {
                    i = stop;
                    continue;
                }
                para = start;
            }
            i = b + 1;
            continue;
        }
        paragraph(para, i, tight, k != 0);
        para = 0;
        match k {
            0 => i = b + 1,
            2 => {
                heading(op.arg, a, i + op.end);
                i = b + 1;
            }
            3 => {
                emit("<hr />\n");
                i = b + 1;
            }
            5 => {
                store_word(6, op.start - op.next);
                i = pre(b + 1, e, a, b, op.next, op.arg);
            }
            6 => i = indented(i, e),
            7 => i = quote(i, e, depth),
            10 => i = html(i, e, raw_kind),
            _ => i = list(i, e, depth, k, op.arg),
        }
    }
    paragraph(para, e, tight, false);
}
fn normalize(n: u32) -> u32 {
    let mut p = 33000u32;
    let mut i = 32u32;
    let mut start = p;
    let mut indent = true;
    let mut size = 0u32;
    while i < 32 + n {
        let mut c = get(i);
        i += 1;
        if c == 13 {
            if i < 32 + n && get(i) == 10 {
                i += 1;
            }
            c = 10;
        }
        if c == 0 {
            size += 2;
            store_word(p, 239);
            store_word(p + 1, 191);
            p += 2;
            c = 189;
        }
        size += 1;
        if c == 9 && indent {
            while (p - start) % 4 != 3 {
                store_word(p, 32);
                p += 1;
            }
            c = 32;
        }
        if c == 10 {
            start = p + 1;
            indent = true;
        } else if c != 32 && c != 62 && c != 45 && c != 43 && c != 42 {
            indent = false;
        }
        store_word(p, c);
        p += 1;
        if size > 16384 {
            panic!("input limit");
        }
    }
    if p > 33000 && get(p - 1) != 10 {
        store_word(p, 10);
        p += 1;
    }
    store_word(p, 0);
    p
}
pub fn render(n: u32) -> u32 {
    let e = normalize(n);
    store_word(2, 100000);
    store_word(5, 1100000);
    store_word(3, 150000);
    store_word(4, 1);
    store_word(0, 1200000);
    blocks(33000, e, 0, false);
    if get(2) > 100000 {
        store_word(4, 0);
        store_word(0, 1200000);
        blocks(33000, e, 0, false);
    }
    get(0) - 1200000
}
