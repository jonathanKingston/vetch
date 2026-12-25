// Generated from Charon LLBC.
import { addU32 as $add, subU32 as $sub, ltU32 as $lt, gtU32 as $gt } from "./scalar.mjs";

function $index(array, index) {
  if (index >= array.length) throw new Error("Rust panic");
  return array[index];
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

const $utf8 = new TextEncoder();
function $text(value) {
  return typeof value === "string" && value.isWellFormed();
}
function $list(value, accepts) {
  if (!Array.isArray(value)) return false;
  for (let i = 0; i < value.length; i++) if (!accepts(value[i])) return false;
  return true;
}
function $remove(value, index) {
  if (index >= value.length) throw new Error("Rust panic");
  return value.splice(index, 1)[0];
}

function $f20(v1, v2) {
  let v0, v3, v4, v5, v6, v7, v8, v9, v10;
  v4 = v1;
  v5 = v2;
  v3 = (v4 >>> $shift(v5));
  v7 = v1;
  v9 = v2;
  v10 = $sub(32, v9);
  v8 = v10;
  v6 = ((v7 << $shift(v8)) >>> 0);
  v0 = ((v3 | v6) >>> 0);
  return v0;
}

function $f21(v1, v2, v3) {
  let v0, v4, v5, v6, v7, v8, v9;
  v4 = v3;
  v6 = v1;
  v8 = v2;
  v9 = v3;
  v7 = ((v8 ^ v9) >>> 0);
  v5 = ((v6 & v7) >>> 0);
  v0 = ((v4 ^ v5) >>> 0);
  return v0;
}

function $f22(v1, v2, v3) {
  let v0, v4, v5, v6, v7, v8, v9, v10, v11;
  v5 = v1;
  v6 = v2;
  v4 = ((v5 & v6) >>> 0);
  v9 = v1;
  v10 = v2;
  v8 = ((v9 ^ v10) >>> 0);
  v11 = v3;
  v7 = ((v8 & v11) >>> 0);
  v0 = ((v4 ^ v7) >>> 0);
  return v0;
}

function $f23(v1) {
  let v0;
  switch (v1) {
    case 0: {
      break;
    }
    case 1: {
      v0 = 1899447441;
      return v0;
    }
    case 2: {
      v0 = 3049323471;
      return v0;
    }
    case 3: {
      v0 = 3921009573;
      return v0;
    }
    case 4: {
      v0 = 961987163;
      return v0;
    }
    case 5: {
      v0 = 1508970993;
      return v0;
    }
    case 6: {
      v0 = 2453635748;
      return v0;
    }
    case 7: {
      v0 = 2870763221;
      return v0;
    }
    case 8: {
      v0 = 3624381080;
      return v0;
    }
    case 9: {
      v0 = 310598401;
      return v0;
    }
    case 10: {
      v0 = 607225278;
      return v0;
    }
    case 11: {
      v0 = 1426881987;
      return v0;
    }
    case 12: {
      v0 = 1925078388;
      return v0;
    }
    case 13: {
      v0 = 2162078206;
      return v0;
    }
    case 14: {
      v0 = 2614888103;
      return v0;
    }
    case 15: {
      v0 = 3248222580;
      return v0;
    }
    case 16: {
      v0 = 3835390401;
      return v0;
    }
    case 17: {
      v0 = 4022224774;
      return v0;
    }
    case 18: {
      v0 = 264347078;
      return v0;
    }
    case 19: {
      v0 = 604807628;
      return v0;
    }
    case 20: {
      v0 = 770255983;
      return v0;
    }
    case 21: {
      v0 = 1249150122;
      return v0;
    }
    case 22: {
      v0 = 1555081692;
      return v0;
    }
    case 23: {
      v0 = 1996064986;
      return v0;
    }
    case 24: {
      v0 = 2554220882;
      return v0;
    }
    case 25: {
      v0 = 2821834349;
      return v0;
    }
    case 26: {
      v0 = 2952996808;
      return v0;
    }
    case 27: {
      v0 = 3210313671;
      return v0;
    }
    case 28: {
      v0 = 3336571891;
      return v0;
    }
    case 29: {
      v0 = 3584528711;
      return v0;
    }
    case 30: {
      v0 = 113926993;
      return v0;
    }
    case 31: {
      v0 = 338241895;
      return v0;
    }
    case 32: {
      v0 = 666307205;
      return v0;
    }
    case 33: {
      v0 = 773529912;
      return v0;
    }
    case 34: {
      v0 = 1294757372;
      return v0;
    }
    case 35: {
      v0 = 1396182291;
      return v0;
    }
    case 36: {
      v0 = 1695183700;
      return v0;
    }
    case 37: {
      v0 = 1986661051;
      return v0;
    }
    case 38: {
      v0 = 2177026350;
      return v0;
    }
    case 39: {
      v0 = 2456956037;
      return v0;
    }
    case 40: {
      v0 = 2730485921;
      return v0;
    }
    case 41: {
      v0 = 2820302411;
      return v0;
    }
    case 42: {
      v0 = 3259730800;
      return v0;
    }
    case 43: {
      v0 = 3345764771;
      return v0;
    }
    case 44: {
      v0 = 3516065817;
      return v0;
    }
    case 45: {
      v0 = 3600352804;
      return v0;
    }
    case 46: {
      v0 = 4094571909;
      return v0;
    }
    case 47: {
      v0 = 275423344;
      return v0;
    }
    case 48: {
      v0 = 430227734;
      return v0;
    }
    case 49: {
      v0 = 506948616;
      return v0;
    }
    case 50: {
      v0 = 659060556;
      return v0;
    }
    case 51: {
      v0 = 883997877;
      return v0;
    }
    case 52: {
      v0 = 958139571;
      return v0;
    }
    case 53: {
      v0 = 1322822218;
      return v0;
    }
    case 54: {
      v0 = 1537002063;
      return v0;
    }
    case 55: {
      v0 = 1747873779;
      return v0;
    }
    case 56: {
      v0 = 1955562222;
      return v0;
    }
    case 57: {
      v0 = 2024104815;
      return v0;
    }
    case 58: {
      v0 = 2227730452;
      return v0;
    }
    case 59: {
      v0 = 2361852424;
      return v0;
    }
    case 60: {
      v0 = 2428436474;
      return v0;
    }
    case 61: {
      v0 = 2756734187;
      return v0;
    }
    case 62: {
      v0 = 3204031479;
      return v0;
    }
    default: {
      v0 = 3329325298;
      return v0;
    }
  }
  v0 = 1116352408;
  return v0;
}

function $f24(v1, v2) {
  let v0, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21;
  v4 = v1;
  v7 = v2;
  v6 = (v7 >>> $shift(24));
  v5 = ((v6 & 255) >>> 0);
  v3 = (v4.push(v5), undefined);
  v9 = v1;
  v12 = v2;
  v11 = (v12 >>> $shift(16));
  v10 = ((v11 & 255) >>> 0);
  v8 = (v9.push(v10), undefined);
  v14 = v1;
  v17 = v2;
  v16 = (v17 >>> $shift(8));
  v15 = ((v16 & 255) >>> 0);
  v13 = (v14.push(v15), undefined);
  v19 = v1;
  v21 = v2;
  v20 = ((v21 & 255) >>> 0);
  v18 = (v19.push(v20), undefined);
  v0 = undefined;
  return v0;
}

function $f25(v1) {
  let v0, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72, v73, v74, v75, v76, v77, v78, v79, v80, v81, v82, v83, v84, v85, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119, v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136, v137, v138, v139, v140, v141, v142, v143, v144, v145, v146, v147, v148, v149, v150, v151, v152, v153, v154, v155, v156, v157, v158, v159, v160, v161, v162, v163, v164, v165, v166, v167, v168, v169, v170, v171, v172, v173, v174, v175, v176, v177, v178, v179, v180, v181, v182, v183, v184, v185, v186, v187, v188, v189, v190, v191, v192, v193, v194, v195, v196, v197, v198, v199, v200, v201, v202, v203, v204, v205, v206, v207, v208, v209, v210, v211, v212, v213, v214, v215, v216, v217, v218, v219, v220, v221, v222, v223, v224, v225, v226, v227, v228, v229, v230, v231, v232, v233, v234, v235, v236, v237, v238, v239, v240, v241, v242, v243, v244, v245, v246, v247, v248, v249, v250, v251, v252, v253, v254, v255, v256, v257, v258, v259, v260, v261;
  v2 = [];
  v3 = 0;
  $loop0: while (true) {
    v5 = v3;
    v7 = v1;
    v6 = v7.length;
    v4 = v5 < v6;
    if (v4) {
    } else {
      break $loop0;
    }
    v9 = v2;
    v12 = v1;
    v13 = v3;
    v11 = $index(v12, v13);
    v10 = v11;
    v8 = (v9.push(v10), undefined);
    v14 = $add(v3, 1);
    v3 = v14;
    continue $loop0;
  }
  v16 = v2;
  v15 = (v16.push(128), undefined);
  $loop0: while (true) {
    v20 = v2;
    v19 = v20.length;
    v18 = $u32_rem(v19, 64);
    v17 = v18 !== 56;
    if (v17) {
    } else {
      break $loop0;
    }
    v22 = v2;
    v21 = (v22.push(0), undefined);
    continue $loop0;
  }
  v25 = v1;
  v24 = v25.length;
  v23 = v24;
  v28 = v2;
  v27 = v28;
  v30 = v23;
  v29 = (v30 >>> $shift(29));
  v26 = $f24(v27, v29);
  v33 = v2;
  v32 = v33;
  v35 = v23;
  v34 = ((v35 << $shift(3)) >>> 0);
  v31 = $f24(v32, v34);
  v36 = 1779033703;
  v37 = 3144134277;
  v38 = 1013904242;
  v39 = 2773480762;
  v40 = 1359893119;
  v41 = 2600822924;
  v42 = 528734635;
  v43 = 1541459225;
  v44 = 0;
  $loop0: while (true) {
    v46 = v44;
    v48 = v2;
    v47 = v48.length;
    v45 = v46 < v47;
    if (v45) {
    } else {
      break $loop0;
    }
    v49 = [];
    v50 = 0;
    $loop1: while (true) {
      v52 = v50;
      v51 = v52 < 16;
      if (v51) {
        v54 = v44;
        v56 = v50;
        v57 = $u32_mul(v56, 4);
        v55 = v57;
        v58 = $add(v54, v55);
        v53 = v58;
        v65 = v2;
        v66 = v53;
        v64 = $index(v65, v66);
        v63 = v64;
        v62 = ((v63 << $shift(24)) >>> 0);
        v70 = v2;
        v72 = v53;
        v73 = $add(v72, 1);
        v71 = v73;
        v69 = $index(v70, v71);
        v68 = v69;
        v67 = ((v68 << $shift(16)) >>> 0);
        v61 = ((v62 | v67) >>> 0);
        v77 = v2;
        v79 = v53;
        v80 = $add(v79, 2);
        v78 = v80;
        v76 = $index(v77, v78);
        v75 = v76;
        v74 = ((v75 << $shift(8)) >>> 0);
        v60 = ((v61 | v74) >>> 0);
        v83 = v2;
        v85 = v53;
        v86 = $add(v85, 3);
        v84 = v86;
        v82 = $index(v83, v84);
        v81 = v82;
        v59 = ((v60 | v81) >>> 0);
        v88 = v49;
        v89 = v59;
        v87 = (v88.push(v89), undefined);
        v90 = $add(v50, 1);
        v50 = v90;
        continue $loop1;
      } else {
        break $loop1;
      }
    }
    $loop1: while (true) {
      v92 = v50;
      v91 = v92 < 64;
      if (v91) {
        v95 = v49;
        v97 = v50;
        v98 = $sub(v97, 15);
        v96 = v98;
        v94 = $index(v95, v96);
        v93 = v94;
        v101 = v49;
        v103 = v50;
        v104 = $sub(v103, 2);
        v102 = v104;
        v100 = $index(v101, v102);
        v99 = v100;
        v108 = v93;
        v107 = $f20(v108, 7);
        v110 = v93;
        v109 = $f20(v110, 18);
        v106 = ((v107 ^ v109) >>> 0);
        v112 = v93;
        v111 = (v112 >>> $shift(3));
        v105 = ((v106 ^ v111) >>> 0);
        v116 = v99;
        v115 = $f20(v116, 17);
        v118 = v99;
        v117 = $f20(v118, 19);
        v114 = ((v115 ^ v117) >>> 0);
        v120 = v99;
        v119 = (v120 >>> $shift(10));
        v113 = ((v114 ^ v119) >>> 0);
        v126 = v49;
        v128 = v50;
        v129 = $sub(v128, 16);
        v127 = v129;
        v125 = $index(v126, v127);
        v124 = v125;
        v130 = v105;
        v123 = (v124 + v130 >>> 0);
        v133 = v49;
        v135 = v50;
        v136 = $sub(v135, 7);
        v134 = v136;
        v132 = $index(v133, v134);
        v131 = v132;
        v122 = (v123 + v131 >>> 0);
        v137 = v113;
        v121 = (v122 + v137 >>> 0);
        v139 = v49;
        v140 = v121;
        v138 = (v139.push(v140), undefined);
        v141 = $add(v50, 1);
        v50 = v141;
        continue $loop1;
      } else {
        break $loop1;
      }
    }
    v142 = v36;
    v143 = v37;
    v144 = v38;
    v145 = v39;
    v146 = v40;
    v147 = v41;
    v148 = v42;
    v149 = v43;
    v50 = 0;
    $loop1: while (true) {
      v151 = v50;
      v150 = v151 < 64;
      if (v150) {
        v155 = v146;
        v154 = $f20(v155, 6);
        v157 = v146;
        v156 = $f20(v157, 11);
        v153 = ((v154 ^ v156) >>> 0);
        v159 = v146;
        v158 = $f20(v159, 25);
        v152 = ((v153 ^ v158) >>> 0);
        v164 = v149;
        v165 = v152;
        v163 = (v164 + v165 >>> 0);
        v167 = v146;
        v168 = v147;
        v169 = v148;
        v166 = $f21(v167, v168, v169);
        v162 = (v163 + v166 >>> 0);
        v172 = v50;
        v171 = v172;
        v170 = $f23(v171);
        v161 = (v162 + v170 >>> 0);
        v175 = v49;
        v176 = v50;
        v174 = $index(v175, v176);
        v173 = v174;
        v160 = (v161 + v173 >>> 0);
        v180 = v142;
        v179 = $f20(v180, 2);
        v182 = v142;
        v181 = $f20(v182, 13);
        v178 = ((v179 ^ v181) >>> 0);
        v184 = v142;
        v183 = $f20(v184, 22);
        v177 = ((v178 ^ v183) >>> 0);
        v186 = v177;
        v188 = v142;
        v189 = v143;
        v190 = v144;
        v187 = $f22(v188, v189, v190);
        v185 = (v186 + v187 >>> 0);
        v191 = v148;
        v149 = v191;
        v192 = v147;
        v148 = v192;
        v193 = v146;
        v147 = v193;
        v195 = v145;
        v196 = v160;
        v194 = (v195 + v196 >>> 0);
        v146 = v194;
        v197 = v144;
        v145 = v197;
        v198 = v143;
        v144 = v198;
        v199 = v142;
        v143 = v199;
        v201 = v160;
        v202 = v185;
        v200 = (v201 + v202 >>> 0);
        v142 = v200;
        v203 = $add(v50, 1);
        v50 = v203;
        continue $loop1;
      } else {
        break $loop1;
      }
    }
    v205 = v36;
    v206 = v142;
    v204 = (v205 + v206 >>> 0);
    v36 = v204;
    v208 = v37;
    v209 = v143;
    v207 = (v208 + v209 >>> 0);
    v37 = v207;
    v211 = v38;
    v212 = v144;
    v210 = (v211 + v212 >>> 0);
    v38 = v210;
    v214 = v39;
    v215 = v145;
    v213 = (v214 + v215 >>> 0);
    v39 = v213;
    v217 = v40;
    v218 = v146;
    v216 = (v217 + v218 >>> 0);
    v40 = v216;
    v220 = v41;
    v221 = v147;
    v219 = (v220 + v221 >>> 0);
    v41 = v219;
    v223 = v42;
    v224 = v148;
    v222 = (v223 + v224 >>> 0);
    v42 = v222;
    v226 = v43;
    v227 = v149;
    v225 = (v226 + v227 >>> 0);
    v43 = v225;
    v228 = $add(v44, 64);
    v44 = v228;
    continue $loop0;
  }
  v229 = [];
  v232 = v229;
  v231 = v232;
  v233 = v36;
  v230 = $f24(v231, v233);
  v236 = v229;
  v235 = v236;
  v237 = v37;
  v234 = $f24(v235, v237);
  v240 = v229;
  v239 = v240;
  v241 = v38;
  v238 = $f24(v239, v241);
  v244 = v229;
  v243 = v244;
  v245 = v39;
  v242 = $f24(v243, v245);
  v248 = v229;
  v247 = v248;
  v249 = v40;
  v246 = $f24(v247, v249);
  v252 = v229;
  v251 = v252;
  v253 = v41;
  v250 = $f24(v251, v253);
  v256 = v229;
  v255 = v256;
  v257 = v42;
  v254 = $f24(v255, v257);
  v260 = v229;
  v259 = v260;
  v261 = v43;
  v258 = $f24(v259, v261);
  v0 = v229;
  return v0;
}

function $f26(v1, v2) {
  if (!($list(v1, $item0 => Number.isInteger($item0) && $item0 >= 0 && $item0 <= 0xffffffff))) throw new TypeError("Invalid Rust value");
  if (!($list(v2, $item0 => Number.isInteger($item0) && $item0 >= 0 && $item0 <= 0xffffffff))) throw new TypeError("Invalid Rust value");
  let v0, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72;
  v3 = [];
  v6 = v1;
  v5 = v6.length;
  v4 = (v5 > 64);
  if (v4) {
    v8 = v1;
    v7 = $f25(v8);
    v3 = v7;
  } else {
    v9 = 0;
    $loop0: while (true) {
      v11 = v9;
      v13 = v1;
      v12 = v13.length;
      v10 = v11 < v12;
      if (v10) {
        v15 = v3;
        v18 = v1;
        v19 = v9;
        v17 = $index(v18, v19);
        v16 = v17;
        v14 = (v15.push(v16), undefined);
        v20 = $add(v9, 1);
        v9 = v20;
        continue $loop0;
      } else {
        break $loop0;
      }
    }
  }
  $loop0: while (true) {
    v23 = v3;
    v22 = v23.length;
    v21 = v22 < 64;
    if (v21) {
    } else {
      break $loop0;
    }
    v25 = v3;
    v24 = (v25.push(0), undefined);
    continue $loop0;
  }
  v26 = [];
  v27 = [];
  v28 = 0;
  $loop0: while (true) {
    v30 = v28;
    v29 = v30 < 64;
    if (v29) {
      v32 = v26;
      v36 = v3;
      v37 = v28;
      v35 = $index(v36, v37);
      v34 = v35;
      v33 = ((v34 ^ 54) >>> 0);
      v31 = (v32.push(v33), undefined);
      v39 = v27;
      v43 = v3;
      v44 = v28;
      v42 = $index(v43, v44);
      v41 = v42;
      v40 = ((v41 ^ 92) >>> 0);
      v38 = (v39.push(v40), undefined);
      v45 = $add(v28, 1);
      v28 = v45;
      continue $loop0;
    } else {
      break $loop0;
    }
  }
  v46 = 0;
  $loop0: while (true) {
    v48 = v46;
    v50 = v2;
    v49 = v50.length;
    v47 = v48 < v49;
    if (v47) {
    } else {
      break $loop0;
    }
    v52 = v26;
    v55 = v2;
    v56 = v46;
    v54 = $index(v55, v56);
    v53 = v54;
    v51 = (v52.push(v53), undefined);
    v57 = $add(v46, 1);
    v46 = v57;
    continue $loop0;
  }
  v60 = v26;
  v59 = v60;
  v58 = $f25(v59);
  v61 = 0;
  $loop0: while (true) {
    v63 = v61;
    v62 = v63 < 32;
    if (v62) {
      v65 = v27;
      v68 = v58;
      v69 = v61;
      v67 = $index(v68, v69);
      v66 = v67;
      v64 = (v65.push(v66), undefined);
      v70 = $add(v61, 1);
      v61 = v70;
      continue $loop0;
    } else {
      break $loop0;
    }
  }
  v72 = v27;
  v71 = v72;
  v0 = $f25(v71);
  return v0;
}

function $f27(v1) {
  if (!($list(v1, $item0 => Number.isInteger($item0) && $item0 >= 0 && $item0 <= 0xffffffff))) throw new TypeError("Invalid Rust value");
  let v0, v2;
  v2 = v1;
  v0 = $f25(v2);
  return v0;
}

export { $f26 as hmac256, $f27 as sha256 };
