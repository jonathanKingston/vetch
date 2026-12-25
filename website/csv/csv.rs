// One event at a time. Resume on the same chunk at end, or on a new
// chunk at zero with the returned state. CRLF is normalized before entry.
pub struct Event {
    pub end: u32,
    pub state: u32,
    pub kind: u32,
}

// States: 0 start, 1 bare, 2 quoted, 3 possible closing quote.
// Events: 0 chunk exhausted, 1 comma, 2 LF, 3 stray quote, 4 trailing text.
pub fn scan(chunk: &[u8], mut end: u32, mut state: u32) -> Event {
    let mut kind = 0u32;
    while (end as usize) < chunk.len() {
        let c = chunk[end as usize];
        end += 1;
        if state == 2 {
            if c == b'"' {
                state = 3;
            }
            continue;
        }
        if c == b',' {
            state = 0;
            kind = 1;
            break;
        }
        if c == b'\n' {
            state = 0;
            kind = 2;
            break;
        }
        if c == b'"' {
            if state == 1 {
                kind = 3;
                break;
            }
            // At field start this opens a quote. After a quote it's escaped.
            state = 2;
            continue;
        }
        if state == 3 {
            state = 1;
            kind = 4;
            break;
        }
        state = 1;
    }
    Event { end, state, kind }
}
