// `for x in &v` and `v.iter()` over vectors of records, `String`s and
// nested vectors in the owned collection subset of the default emitter.

pub struct Item {
    pub name: String,
    pub qty: u32,
}

fn stock(extra: &str, qty: u32) -> Vec<Item> {
    let mut items = Vec::new();
    items.push(Item { name: String::from("apple"), qty: 3 });
    items.push(Item { name: String::from("pear"), qty: 0 });
    items.push(Item { name: extra.to_string(), qty });
    items
}

pub fn in_stock(prefix: &str, extra: &str, qty: u32) -> Vec<String> {
    let items = stock(extra, qty);
    let mut out = Vec::new();
    for item in items.iter() {
        if item.qty > 0 && item.name.starts_with(prefix) {
            out.push(item.name.clone());
        }
    }
    out
}

pub fn total_qty(extra: &str, qty: u32) -> u32 {
    let items = stock(extra, qty);
    let mut total = 0;
    for item in &items {
        total += item.qty;
    }
    total
}

pub fn name_bytes(a: &str, b: &str) -> u32 {
    let mut names = Vec::new();
    names.push(a.to_string());
    names.push(b.to_string());
    names.push(a.to_string() + b);
    let mut total = 0;
    for name in &names {
        total += name.len() as u32;
    }
    total
}

pub fn grid_sum(rows: u32, scale: u32) -> u32 {
    let mut grid: Vec<Vec<u32>> = Vec::new();
    let mut i = 0;
    while i < rows {
        let mut row = Vec::new();
        row.push(i);
        row.push(i * scale);
        grid.push(row);
        i += 1;
    }
    let mut total = 0;
    for row in &grid {
        for x in row {
            total += *x;
        }
    }
    total
}
