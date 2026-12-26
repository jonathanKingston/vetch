//! Closed pair of decimal helpers checked by JsCoreParseHelper. Both
//! functions are validated and reparsed like ordinary builder declarations.
use super::{
    Binary::*, BuildError, Expr, ExprKind, ModuleBuilder, NumericIndex, Stmt, StmtKind, Symbol,
};

impl ModuleBuilder {
    /// Append one parser and fallback selector for all i32/u32 uses in a
    /// module. Only the two hygienic function names leave the builder.
    pub fn decimal_parser(
        &mut self,
        declarations: &mut Vec<Stmt>,
    ) -> Result<[Symbol; 2], BuildError> {
        let parse = self.symbol("parseDecimal")?;
        let parsed_or = self.symbol("parsedOr")?;
        // The proof names each local explicitly. These fixed, private
        // names cannot clash with generated ($-prefixed) bindings. Keep
        // normal symbol ownership, scope and reference-count validation.
        let mut local = |name: &'static str| -> Result<Symbol, BuildError> {
            let mut symbol = self.symbol(name)?;
            symbol.name = name.into();
            Ok(symbol)
        };
        let text = local("text")?;
        let signed = local("signed")?;
        let length = local("length")?;
        let first = local("first")?;
        let negative = local("negative")?;
        let i = local("i")?;
        let limit = local("limit")?;
        let value = local("value")?;
        let digit = local("digit")?;
        let result = local("result")?;
        let fallback = local("fallback")?;

        let read = Expr::local;
        let n = Expr::i32;
        let bin = Expr::binary;
        let reject = |test| Stmt(StmtKind::ReturnUndefinedIf(test));
        let sign = Expr::logical_and(read(&signed), bin(Equal, read(&first), n(45)));
        let prefix = Expr::logical_or(read(&negative), bin(Equal, read(&first), n(43)));
        let bound = Expr::conditional(
            read(&signed),
            Expr::conditional(read(&negative), Expr::number(1 << 31)?, n(i32::MAX)),
            Expr::number(u32::MAX.into())?,
        );
        // i starts at 0 or 1 and is read only inside i < length. This
        // private token and the immutable text never escape the helper.
        let unit = Expr::text_code_unit(&text, &NumericIndex(i.clone()));
        let invalid = Expr::logical_or(
            bin(Less, read(&digit), n(0)),
            bin(Greater, read(&digit), n(9)),
        );
        // At loop entry value <= 2^32 - 1, hence even an overflowing
        // digit computes an exact integer before the limit check.
        let next = bin(Add, bin(Mul, read(&value), n(10)), read(&digit));
        let step = vec![
            Stmt::constant(&digit, bin(Sub, unit, n(48))),
            reject(invalid),
            Stmt::assign(&value, next),
            reject(bin(Greater, read(&value), read(&limit))),
            Stmt::add_assign(&i, n(1)),
        ];
        let body = vec![
            Stmt::constant(&length, Expr::byte_slice_length(&text)),
            reject(bin(Equal, read(&length), n(0))),
            Stmt::constant(&first, Expr(ExprKind::TextFirstUnit(text.clone()))),
            Stmt::constant(&negative, sign),
            Stmt::mutable(&i, Expr::conditional(prefix, n(1), n(0))),
            reject(bin(Equal, read(&i), read(&length))),
            Stmt::constant(&limit, bound),
            Stmt::mutable(&value, n(0)),
            Stmt::while_(bin(Less, read(&i), read(&length)), step),
            // Subtraction normalizes "-0" to Rust's integer zero.
            Stmt::return_(Expr::conditional(
                read(&negative),
                bin(Sub, n(0), read(&value)),
                read(&value),
            )),
        ];
        let select = Expr::conditional(
            bin(Equal, read(&result), Expr::unit()),
            read(&fallback),
            read(&result),
        );
        declarations.push(Stmt::function(&parse, vec![text, signed], body));
        declarations.push(Stmt::function(
            &parsed_or,
            vec![result, fallback],
            vec![Stmt::return_(select)],
        ));
        Ok([parse, parsed_or])
    }
}
