//! Fuse a checked byte-slice conversion only when the Result and array
//! are moved directly into their consumers and their storage ends there.
use super::*;

struct Unary<'a> {
    src: usize,
    dst: usize,
    sig: &'a V,
}

impl<'a> Module<'a> {
    fn unary_move(&self, stmt: &V, expected: &str) -> Option<Unary<'a>> {
        let x = &stmt["kind"]["Call"];
        let call = &x["call"];
        let [arg] = list(&call["args"]).ok()? else {
            return None;
        };
        let i = id(&call["func"]["Regular"]["kind"]["Fun"]).ok()?;
        let d = &self.t["fun_decls"][i];
        if path(d).ok()? != expected || self.emits_body(d, expected) {
            return None;
        }
        Some(Unary {
            src: id(&arg["Move"]["kind"]["Local"]).ok()?,
            dst: id(&x["dest"]["kind"]["Local"]).ok()?,
            sig: &d["signature"],
        })
    }

    pub(super) fn be_read(&self, stmts: &[V]) -> Option<(usize, usize)> {
        let [convert, end_src, unwrap, end_result, decode, end_array, ..] = stmts else {
            return None;
        };
        let a = self.unary_move(convert, "core::convert::try_into")?;
        let b = self.unary_move(unwrap, "core::result::unwrap")?;
        let c = self.unary_move(decode, "core::num::from_be_bytes")?;
        if a.dst != b.src
            || b.dst != c.src
            || end_src["kind"]["StorageDead"] != a.src
            || end_result["kind"]["StorageDead"] != b.src
            || end_array["kind"]["StorageDead"] != c.src
            || a.sig["output"] != b.sig["inputs"][0]
            || b.sig["output"] != c.sig["inputs"][0]
            || ops::array_len(&b.sig["output"]).ok()? != 4
            || scalar(&c.sig["output"]) != "U32"
        {
            return None;
        }
        Some((a.src, c.dst))
    }
}

// Only skip successful iterations when all of their writes except the
// slot store are to loop-local temporaries. Any additional statement,
// branch effect or changed data flow falls back to the original loop.
fn live(stmt: &V) -> Option<usize> {
    id(&stmt["kind"]["StorageLive"]).ok()
}

fn deref_of(place: &V, local: usize) -> bool {
    let p = &place["kind"]["Projection"];
    p[1] == "Deref" && p[0]["kind"]["Local"] == local
}

fn assignment(stmt: &V, dst: usize) -> Option<&V> {
    let a = &stmt["kind"]["Assign"];
    (a[0]["kind"]["Local"] == dst).then_some(&a[1])
}

fn some_field(place: &V, option: usize, index: usize) -> bool {
    let field = &place["kind"]["Projection"];
    let pair = &field[0]["kind"]["Projection"];
    pair[0]["kind"]["Local"] == option
        && pair[1]["Field"][0] == 1
        && pair[1]["Field"][1] == 0
        && field[1]["Field"][0].is_null()
        && field[1]["Field"][1] == index
}

// Match None => break, Some(_) => fall through.
fn option_switch(stmt: &V, option: usize) -> Option<()> {
    let s = &stmt["kind"]["Switch"];
    let data = &s["data"];
    let [none, some] = list(&data["branches"]).ok()? else {
        return None;
    };
    let [exit, body] = list(&s["branches"]).ok()? else {
        return None;
    };
    let [stop] = list(&exit["statements"]).ok()? else {
        return None;
    };
    (data["scrutinee"]["Discriminant"]["kind"]["Local"] == option
        && data["fallback"].is_null()
        && literal(&none[0]).ok()? == "0"
        && none[1] == 0
        && literal(&some[0]).ok()? == "1"
        && some[1] == 1
        && stop["kind"]["Break"] == 0
        && list(&body["statements"]).ok()?.is_empty())
    .then_some(())
}

impl Module<'_> {
    pub(super) fn zip_be_loop(&self, block: &V) -> Option<usize> {
        // Reborrow the same local zip each time and call its opaque next.
        let [
            opt,
            recv,
            borrow,
            take,
            alias,
            advance,
            end,
            switch,
            rest @ ..,
        ] = list(&block["statements"]).ok()?
        else {
            return None;
        };
        let option = live(opt)?;
        let receiver = live(recv)?;
        let temp = live(borrow)?;
        let init = &assignment(take, temp)?["Ref"];
        let zip = id(&init["place"]["kind"]["Local"]).ok()?;
        let reborrow = &assignment(alias, receiver)?["Ref"];
        let next = self.unary_move(advance, "core::iter::adapters::zip::next")?;
        if init["kind"] != "Mut"
            || reborrow["kind"] != "TwoPhaseMut"
            || !deref_of(&reborrow["place"], temp)
            || next.src != receiver
            || next.dst != option
            || end["kind"]["StorageDead"] != receiver
        {
            return None;
        }
        option_switch(switch, option)?;

        // Destructure Some((slot, chunk)), then borrow the chunk for a
        // checked read. Require the same immediate moves as the scalar path.
        let [
            slot,
            left,
            chunk,
            right,
            word,
            array,
            result,
            slice,
            shared,
            tail @ ..,
        ] = rest
        else {
            return None;
        };
        let slot = live(slot)?;
        let chunk = live(chunk)?;
        let word = live(word)?;
        let slice = live(slice)?;
        let bytes = &assignment(shared, slice)?["Ref"];
        let (src, dst) = self.be_read(tail)?;
        if !some_field(&assignment(left, slot)?["Use"][0]["Move"], option, 0)
            || !some_field(&assignment(right, chunk)?["Use"][0]["Copy"][0], option, 1)
            || bytes["kind"] != "Shared"
            || !deref_of(&bytes["place"], chunk)
            || src != slice
            || dst != word
            || tail[0]["kind"]["Call"]["dest"]["kind"]["Local"] != live(result)?
            || tail[2]["kind"]["Call"]["dest"]["kind"]["Local"] != live(array)?
        {
            return None;
        }

        // Store exactly the read word, release the temporaries and repeat.
        let [store, ends @ .., again] = &tail[6..] else {
            return None;
        };
        let put = &store["kind"]["Assign"];
        let locals = [word, chunk, slot, temp, option];
        if !deref_of(&put[0], slot)
            || scalar(&put[0]["ty"]) != "U32"
            || put[1]["Use"][0]["Move"]["kind"]["Local"] != word
            || ends.len() != locals.len()
            || !ends
                .iter()
                .zip(locals)
                .all(|(s, i)| s["kind"]["StorageDead"] == i)
            || again["kind"]["Continue"] != 0
        {
            return None;
        }
        Some(zip)
    }
}
