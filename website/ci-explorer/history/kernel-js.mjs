// Generated from Charon LLBC.
import { addU32 as $add, subU32 as $sub, ltU32 as $lt, gtU32 as $gt } from "./scalar.mjs";

function $u32(value) {
  if (!Number.isInteger(value) || value < 0 || value > 0xffffffff) {
    throw new RangeError("Expected a Rust u32");
  }
}

function $u32_mul(left, right) {
  const product = left * right;
  if (product > 0xffffffff) throw new Error("Rust panic");
  return product;
}
function $u32_div(left, right) {
  if (right === 0) throw new Error("Rust panic");
  return Math.floor(left / right);
}
function $u32_rem(left, right) {
  if (right === 0) throw new Error("Rust panic");
  return left % right;
}

function $shift(amount) {
  if (amount < 0 || amount > 31) throw new Error("Rust panic");
  return amount;
}

function $f20(v1, v2) {
  $u32(v1);
  $u32(v2);
  let v0, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54;
  v4 = v1;
  v3 = (v4 >>> $shift(6));
  v6 = v1;
  v5 = ((v6 & 63) >>> 0);
  v8 = v3;
  v7 = $gt(v8, 4);
  if (v7) {
    v0 = 1023;
  } else {
    v10 = v2;
    v9 = v10 === 124;
    if (v9) {
      v12 = v3;
      v11 = $lt(v12, 4);
      if (v11) {
        v14 = v5;
        v13 = $gt(v14, 0);
        if (v13) {
          v16 = v3;
          v17 = $add(v16, 1);
          v15 = v17;
          v0 = ((v15 << $shift(6)) >>> 0);
        } else {
          v0 = 1023;
        }
      } else {
        v0 = 1023;
      }
    } else {
      v20 = v2;
      v19 = (v20 >= 48);
      if (v19) {
        v21 = v2;
        v18 = (v21 <= 57);
      } else {
        v18 = false;
      }
      v23 = v3;
      v22 = $lt(v23, 3);
      if (v22) {
        v26 = v2;
        v25 = (v26 >= 97);
        if (v25) {
          v27 = v2;
          v24 = (v27 <= 122);
        } else {
          v24 = false;
        }
        v29 = v5;
        v28 = $lt(v29, 24);
        if (v28) {
          v30 = v24;
          if (v30) {
          } else {
            v31 = v18;
            if (v31) {
            } else {
              v33 = v2;
              v32 = v33 === 45;
              if (v32) {
              } else {
                v35 = v2;
                v34 = v35 === 95;
                if (v34) {
                } else {
                  v0 = 1023;
                  return v0;
                }
              }
            }
          }
          v36 = v1;
          v37 = $add(v36, 1);
          v0 = v37;
        } else {
          v0 = 1023;
          return v0;
        }
      } else {
        v39 = v3;
        v38 = v39 === 3;
        if (v38) {
          v41 = v5;
          v40 = v41 === 0;
          if (v40) {
            v43 = v2;
            v42 = v43 === 80;
            if (v42) {
            } else {
              v45 = v2;
              v44 = v45 === 70;
              if (v44) {
              } else {
                v47 = v2;
                v46 = v47 === 83;
                if (v46) {
                } else {
                  v0 = 1023;
                  return v0;
                }
              }
            }
            v48 = v1;
            v49 = $add(v48, 1);
            v0 = v49;
          } else {
            v0 = 1023;
            return v0;
          }
        } else {
          v50 = v18;
          if (v50) {
            v52 = v5;
            v51 = $lt(v52, 7);
            if (v51) {
            } else {
              v0 = 1023;
              return v0;
            }
            v53 = v1;
            v54 = $add(v53, 1);
            v0 = v54;
          } else {
            v0 = 1023;
            return v0;
          }
        }
      }
    }
  }
  return v0;
}

function $f21(v1) {
  $u32(v1);
  let v0, v2, v3, v4, v5, v6;
  v4 = v1;
  v3 = (v4 >>> $shift(6));
  v2 = v3 === 4;
  if (v2) {
  } else {
    v0 = false;
    return v0;
  }
  v6 = v1;
  v5 = ((v6 & 63) >>> 0);
  v0 = $gt(v5, 0);
  return v0;
}

function $f22(v1, v2) {
  $u32(v1);
  $u32(v2);
  let v0, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18;
  v4 = v2;
  v3 = $lt(v4, 48);
  if (v3) {
  } else {
    v6 = v2;
    v5 = $gt(v6, 57);
    if (v5) {
    } else {
      v8 = v1;
      v7 = $gt(v8, 360000);
      if (v7) {
      } else {
        v11 = v1;
        v12 = $u32_mul(v11, 10);
        v10 = v12;
        v14 = v2;
        v15 = $sub(v14, 48);
        v13 = v15;
        v16 = $add(v10, v13);
        v9 = v16;
        v18 = v9;
        v17 = $gt(v18, 3600000);
        if (v17) {
          v0 = 3600001;
        } else {
          v0 = v9;
        }
        return v0;
      }
    }
  }
  v0 = 3600001;
  return v0;
}

function $f23(v1, v2) {
  $u32(v1);
  $u32(v2);
  let v0, v3, v4, v5;
  v3 = v1;
  v4 = v2;
  v5 = $add(v3, v4);
  v0 = v5;
  return v0;
}

function $f24(v1) {
  $u32(v1);
  let v0, v2, v3, v4, v5, v6, v7;
  v3 = v1;
  v2 = v3 === 80;
  if (v2) {
  } else {
    v5 = v1;
    v4 = v5 === 70;
    if (v4) {
      v0 = 1;
    } else {
      v7 = v1;
      v6 = v7 === 83;
      if (v6) {
        v0 = 2;
      } else {
        v0 = 3;
      }
    }
    return v0;
  }
  v0 = 0;
  return v0;
}

export { $f20 as record_byte, $f21 as completed_record, $f22 as duration_byte, $f23 as checked_tally, $f24 as outcome_id };
