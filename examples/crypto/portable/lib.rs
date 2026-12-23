// FIPS 180-4 §§4–6. Byte-oriented, bounded lab inputs only.
fn rotr(x: u32, n: u32) -> u32 {
    (x >> n) | (x << (32 - n))
}

fn choose(x: u32, y: u32, z: u32) -> u32 {
    z ^ (x & (y ^ z))
}

fn majority(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ ((x ^ y) & z)
}

fn constant(i: u32) -> u32 {
    match i {
        0 => 0x428a2f98,
        1 => 0x71374491,
        2 => 0xb5c0fbcf,
        3 => 0xe9b5dba5,
        4 => 0x3956c25b,
        5 => 0x59f111f1,
        6 => 0x923f82a4,
        7 => 0xab1c5ed5,
        8 => 0xd807aa98,
        9 => 0x12835b01,
        10 => 0x243185be,
        11 => 0x550c7dc3,
        12 => 0x72be5d74,
        13 => 0x80deb1fe,
        14 => 0x9bdc06a7,
        15 => 0xc19bf174,
        16 => 0xe49b69c1,
        17 => 0xefbe4786,
        18 => 0x0fc19dc6,
        19 => 0x240ca1cc,
        20 => 0x2de92c6f,
        21 => 0x4a7484aa,
        22 => 0x5cb0a9dc,
        23 => 0x76f988da,
        24 => 0x983e5152,
        25 => 0xa831c66d,
        26 => 0xb00327c8,
        27 => 0xbf597fc7,
        28 => 0xc6e00bf3,
        29 => 0xd5a79147,
        30 => 0x06ca6351,
        31 => 0x14292967,
        32 => 0x27b70a85,
        33 => 0x2e1b2138,
        34 => 0x4d2c6dfc,
        35 => 0x53380d13,
        36 => 0x650a7354,
        37 => 0x766a0abb,
        38 => 0x81c2c92e,
        39 => 0x92722c85,
        40 => 0xa2bfe8a1,
        41 => 0xa81a664b,
        42 => 0xc24b8b70,
        43 => 0xc76c51a3,
        44 => 0xd192e819,
        45 => 0xd6990624,
        46 => 0xf40e3585,
        47 => 0x106aa070,
        48 => 0x19a4c116,
        49 => 0x1e376c08,
        50 => 0x2748774c,
        51 => 0x34b0bcb5,
        52 => 0x391c0cb3,
        53 => 0x4ed8aa4a,
        54 => 0x5b9cca4f,
        55 => 0x682e6ff3,
        56 => 0x748f82ee,
        57 => 0x78a5636f,
        58 => 0x84c87814,
        59 => 0x8cc70208,
        60 => 0x90befffa,
        61 => 0xa4506ceb,
        62 => 0xbef9a3f7,
        _ => 0xc67178f2,
    }
}

fn write_word(out: &mut Vec<u32>, x: u32) {
    out.push((x >> 24) & 255);
    out.push((x >> 16) & 255);
    out.push((x >> 8) & 255);
    out.push(x & 255);
}

fn hash(message: &Vec<u32>) -> Vec<u32> {
    let mut data = Vec::new();
    let mut i = 0;
    while i < message.len() {
        data.push(message[i]);
        i += 1;
    }
    data.push(128);
    while data.len() % 64 != 56 {
        data.push(0);
    }
    let len = message.len() as u32;
    write_word(&mut data, len >> 29);
    write_word(&mut data, len << 3);

    let mut h0 = 0x6a09e667u32;
    let mut h1 = 0xbb67ae85u32;
    let mut h2 = 0x3c6ef372u32;
    let mut h3 = 0xa54ff53au32;
    let mut h4 = 0x510e527fu32;
    let mut h5 = 0x9b05688cu32;
    let mut h6 = 0x1f83d9abu32;
    let mut h7 = 0x5be0cd19u32;

    let mut offset = 0;
    while offset < data.len() {
        let mut w = Vec::new();
        let mut j = 0;
        while j < 16 {
            let p = offset + j * 4;
            let word = (data[p] << 24) | (data[p + 1] << 16) | (data[p + 2] << 8) | data[p + 3];
            w.push(word);
            j += 1;
        }
        while j < 64 {
            let x = w[j - 15];
            let y = w[j - 2];
            let s0 = rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3);
            let s1 = rotr(y, 17) ^ rotr(y, 19) ^ (y >> 10);
            let next = w[j - 16]
                .wrapping_add(s0)
                .wrapping_add(w[j - 7])
                .wrapping_add(s1);
            w.push(next);
            j += 1;
        }
        let mut a = h0;
        let mut b = h1;
        let mut c = h2;
        let mut d = h3;
        let mut e = h4;
        let mut f = h5;
        let mut g = h6;
        let mut h = h7;
        j = 0;
        while j < 64 {
            let big1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            let t1 = h
                .wrapping_add(big1)
                .wrapping_add(choose(e, f, g))
                .wrapping_add(constant(j as u32))
                .wrapping_add(w[j]);
            let big0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            let t2 = big0.wrapping_add(majority(a, b, c));
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
            j += 1;
        }
        h0 = h0.wrapping_add(a);
        h1 = h1.wrapping_add(b);
        h2 = h2.wrapping_add(c);
        h3 = h3.wrapping_add(d);
        h4 = h4.wrapping_add(e);
        h5 = h5.wrapping_add(f);
        h6 = h6.wrapping_add(g);
        h7 = h7.wrapping_add(h);
        offset += 64;
    }
    let mut out = Vec::new();
    write_word(&mut out, h0);
    write_word(&mut out, h1);
    write_word(&mut out, h2);
    write_word(&mut out, h3);
    write_word(&mut out, h4);
    write_word(&mut out, h5);
    write_word(&mut out, h6);
    write_word(&mut out, h7);
    out
}

pub fn hmac256(key: &Vec<u32>, message: &Vec<u32>) -> Vec<u32> {
    let mut k = Vec::new();
    if key.len() > 64 {
        k = hash(key);
    } else {
        let mut i = 0;
        while i < key.len() {
            k.push(key[i]);
            i += 1;
        }
    }
    while k.len() < 64 {
        k.push(0);
    }
    let mut inner = Vec::new();
    let mut outer = Vec::new();
    let mut j = 0;
    while j < 64 {
        inner.push(k[j] ^ 0x36);
        outer.push(k[j] ^ 0x5c);
        j += 1;
    }
    let mut m = 0;
    while m < message.len() {
        inner.push(message[m]);
        m += 1;
    }
    let tag = hash(&inner);
    let mut t = 0;
    while t < 32 {
        outer.push(tag[t]);
        t += 1;
    }
    hash(&outer)
}

pub fn sha256(message: &Vec<u32>) -> Vec<u32> {
    hash(message)
}
