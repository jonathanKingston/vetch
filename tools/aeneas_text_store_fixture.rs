pub struct Msg {
    pub name: String,
}

pub fn set(st: &mut Msg, n: &str) {
    st.name = String::from(n);
}

#[cfg(text_oracle)]
fn main() {
    let texts = ["", "a", "β", "𝄞", "a\0b", "\r\n", "e\u{301}", "🙂"];
    for before in texts {
        for value in texts {
            let mut st = Msg {
                name: String::from(before),
            };
            set(&mut st, value);
            println!(
                "[{:?},{:?},{:?}]",
                before.as_bytes(),
                value.as_bytes(),
                st.name.as_bytes()
            );
        }
    }
}
