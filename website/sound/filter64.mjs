// Generated from Charon LLBC.
function $f64(value) {
  if (typeof value !== "number") throw new TypeError("Expected a Rust f64");
}

function $f20(v1, v2, v3) {
  $f64(v1);
  $f64(v2);
  $f64(v3);
  let v0, v4, v5, v6, v7, v8, v9;
  v4 = v2;
  v6 = v3;
  v8 = v1;
  v9 = v2;
  v7 = (v8 - v9);
  v5 = (v6 * v7);
  v0 = (v4 + v5);
  return v0;
}

export { $f20 as low_pass };
