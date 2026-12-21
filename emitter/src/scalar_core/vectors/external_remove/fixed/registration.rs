//! A closed constructor for a fresh three-field state and a finite sequence
//! of checked event registrations. Reuse the same application record,
//! method projection and Result-consumer checks as ordered removal.
use super::*;
use crate::scalar_core::owned_text::projected_mut::hash_change::checked;
use l::callback_routes::{Callbacks, Site, Transfer};
mod prefix;
mod target;
pub(crate) use target::Body as Handler;

const SHAPE: &str = "registration requires the original fresh state constructor";
const SITE: &str = "expected checked callback, attachment and append in order";

pub(crate) struct Constructor {
    pub(crate) state: Id,
    pub(crate) initial: prefix::Initial,
    pub(crate) update: checked::Update,
    pub(crate) lookup: Id,
    pub(crate) selector: String,
    pub(crate) registrations: Vec<Registration>,
}
pub(crate) struct Registration {
    pub(crate) target: Id,
    pub(crate) body: Handler,
    pub(crate) host: Id,
    pub(crate) event: Id,
    pub(crate) attach: Step,
}

fn assign(f: &mut Frame<'_>, dest: Id, value: Value) -> Result<()> {
    require(
        *f.next()? == json!({"Assign":[f.place(dest)?,value]}),
        SHAPE,
    )
}

fn move_value(f: &mut Frame<'_>, dest: Id, src: Id) -> Result<()> {
    require(f.ty(dest)? == f.ty(src)?, SHAPE)?;
    assign(f, dest, json!({"Use":[f.moved(src)?,"Yes"]}))
}

// The resolver authenticated the cast/Copy on the original declaration. The
// frame consumes that same row, then checks every other argument and unwind.
fn forward(
    f: &mut Frame<'_>,
    edge: &Transfer,
    dest: Id,
    mut args: Vec<Value>,
    regions: usize,
) -> Result<()> {
    let temp = f.live()?;
    require(
        temp == edge.temporary
            && f.position() == edge.assignment
            && edge.destination == dest
            && args.len() == edge.argument,
        SITE,
    )?;
    f.next()?;
    args.push(f.moved(temp)?);
    require(
        f.call(dest, &args, regions, &[], None)? == edge.callee,
        SITE,
    )?;
    f.dead(&[temp])
}

struct Sequence<'a, 's> {
    check: Check<'a, 's>,
    vector: &'s Value,
    element: &'s Value,
    state: Id,
    receiver: Id,
}
impl<'s> Sequence<'_, 's> {
    fn wrapper(&self, site: &Site, edge: &Transfer, pointer: &Value) -> Result<Id> {
        let source = self.check.source;
        let wrapper = declaration(source, edge.caller)?;
        require(
            edge.input == Some(1)
                && edge.callee == site.host
                && wrapper.signature["inputs"] == json!([pointer]),
            SITE,
        )?;
        let mut f = Frame::new(wrapper, std::slice::from_ref(pointer), self.element, None)?;
        forward(&mut f, edge, 0, vec![], 0)?;
        f.dead(&[1])?;
        f.finish()?;
        let target = declaration(source, site.target)?;
        let [_, event] = target.signature["inputs"]
            .as_array()
            .ok_or(SITE)?
            .as_slice()
        else {
            return Err(SITE.into());
        };
        let event_id = trivial(source, self.check.records, event)?;
        require(
            matches!(product(source,event)?.1,[field] if field["ty"]==unsigned("U32"))
                && matches!(product(source,self.element)?.1,[field] if field["ty"]==unsigned("U32"))
                && self.check.records.host_regions.get(&site.host) == Some(&0),
            SITE,
        )?;
        Ok(event_id)
    }

    fn append(&self, f: &mut Frame<'s>, owner: Value, handle: Id) -> Result<()> {
        let effect = f.live()?;
        let loan = f.live()?;
        let origin = same_path(owner, json!({"Field":[null,2]}), self.vector);
        f.borrow(loan, origin, "TwoPhaseMut", self.check.unit)?;
        let arg = f.live()?;
        move_value(f, arg, handle)?;
        let allocator = self.check.records.vectors.global_allocator.ok_or(SITE)?;
        let alloc = json!({"Untagged":{"Adt":{"id":allocator,"generics":empty(),"builtin":null}}});
        f.push(
            effect,
            &[f.moved(loan)?, f.moved(arg)?],
            &[self.element, &alloc],
            self.check.records,
        )?;
        f.dead(&[arg, loan, effect])
    }

    fn attach(
        &self,
        f: &mut Frame<'s>,
        handle: Id,
        reuse: Option<(&Value, String)>,
    ) -> Result<Step> {
        require(f.ty(handle)? == self.element, SITE)?;
        f.mention(handle)?;
        self.check.consume(
            f,
            Removal {
                field: 2,
                element: self.element,
                row: handle,
            },
            reuse,
        )
    }

    fn helper(&self, f: &mut Frame<'s>, cast: &Transfer, copy: &Transfer) -> Result<Step> {
        let unit = self.check.unit;
        let dest = f.live()?;
        require(f.ty(dest)? == unit, SITE)?;
        let write = f.live()?;
        let held = f.live()?;
        f.borrow(held, f.place(self.state)?, "Mut", unit)?;
        f.borrow(write, f.deref(held)?, "TwoPhaseMut", unit)?;
        let read = f.live()?;
        let base = f.live()?;
        f.borrow(base, f.place(self.receiver)?, "Shared", unit)?;
        f.borrow(read, f.deref(base)?, "Shared", unit)?;
        let (text, original, kind) = f.text(self.check.records, self.check.string)?;
        let args = vec![f.moved(write)?, f.moved(read)?, f.moved(text)?];
        forward(f, cast, dest, args, 3)?;
        f.dead(&[text, read, write, original, base, held, dest])?;
        let receiver = f.ty(self.receiver)?;
        let params = [
            mutable(self.check.owner),
            shared(1, receiver),
            shared(2, self.check.string),
            f.ty(cast.temporary)?.clone(),
        ];
        let declaration = declaration(self.check.source, cast.callee)?;
        require(copy.caller == cast.callee && copy.input == Some(4), SITE)?;
        let mut h = Frame::new(declaration, &params, unit, None)?;
        let handle = h.live()?;
        forward(&mut h, copy, handle, vec![], 0)?;
        let step = self.attach(&mut h, handle, Some((receiver, kind)))?;
        let owner = h.deref(1)?;
        self.append(&mut h, owner, handle)?;
        h.unit(unit)?;
        h.dead(&[handle, 4, 3, 2, 1])?;
        h.finish()?;
        Ok(step)
    }
}

pub(crate) fn check<'s>(
    source: &'s l::Source,
    root: &'s l::Declaration,
    records: &RecordContext<'s>,
    callbacks: &Callbacks,
) -> Result<Constructor> {
    let owner = &root.signature["output"];
    let (ty, fields) = product(source, owner)?;
    let [model, optional, vector] = fields else {
        return Err(SHAPE.into());
    };
    require(
        source.charon_version == "0.1.343"
            && source.translated.preset == "Aeneas"
            && !source.has_errors
            && callbacks.state_export == root.def_id
            && callbacks.state_type == ty.def_id
            && callbacks.sites.len() <= 255,
        SHAPE,
    )?;
    let vector = &vector["ty"];
    let row = &vector["Untagged"]["Adt"]["generics"]["types"][0];
    let typed: l::Untagged<l::Type> = serde_json::from_value(vector.clone()).map_err(|_| SHAPE)?;
    require(
        records.vectors.element_json(typed.get())? == Some(row),
        SHAPE,
    )?;
    trivial(source, records, row)?;
    let mut f = Frame::new(root, &[], owner, None)?;
    let state = f.live()?;
    let (initial, unit, string) = prefix::check(
        &mut f,
        source,
        records,
        state,
        &model["ty"],
        &optional["ty"],
        vector,
    )?;
    let receiver = f.live()?;
    let receiver_type = f.ty(receiver)?;
    trivial(source, records, receiver_type)?;
    let (text, held, selector) = f.text(records, string)?;
    let lookup = f.call(receiver, &[f.moved(text)?], 1, &[], None)?;
    ordinary(source, lookup, &[&shared(0, string)], receiver_type)?;
    f.dead(&[text])?;
    f.mention(receiver)?;
    f.dead(&[held])?;
    let seq = Sequence {
        check: Check {
            source,
            records,
            owner,
            unit,
            string,
        },
        state,
        receiver,
        vector,
        element: row,
    };
    let mut registrations = Vec::new();
    let mut final_handle = None;
    for site in &callbacks.sites {
        require(final_handle.is_none(), SITE)?;
        let edges = &site.transfers;
        let cast = edges.first().ok_or(SITE)?;
        let last = edges.last().ok_or(SITE)?;
        require(cast.caller == root.def_id && cast.input.is_none(), SITE)?;
        let event = seq.wrapper(site, last, f.ty(cast.temporary)?)?;
        let attach = match edges.as_slice() {
            [_, copy, _] => seq.helper(&mut f, cast, copy)?,
            [_, _] => {
                let handle = f.live()?;
                forward(&mut f, cast, handle, vec![], 0)?;
                let step = seq.attach(&mut f, handle, None)?;
                let origin = f.place(state)?;
                seq.append(&mut f, origin, handle)?;
                final_handle = Some(handle);
                step
            }
            _ => return Err(SITE.into()),
        };
        registrations.push(Registration {
            target: site.target,
            body: target::check(source, site.target, owner, unit)?,
            host: site.host,
            event,
            attach,
        });
    }
    move_value(&mut f, 0, state)?;
    if let Some(handle) = final_handle {
        f.dead(&[handle])?;
    }
    f.dead(&[receiver])?;
    f.release_moved(state)?;
    f.dead(&[state])?;
    f.finish()?;
    let update = checked::check(source, initial.update, &model["ty"], records)?;
    Ok(Constructor {
        update,
        state: ty.def_id,
        initial,
        lookup,
        selector,
        registrations,
    })
}
