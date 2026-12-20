// Generated from Charon LLBC.
import { binding_all_tracks as $host_all_tracks } from "./tab-audio-host.mjs";

import { binding_analyser_fft as $host_analyser_fft } from "./tab-audio-host.mjs";

import { binding_analyser_smoothing as $host_analyser_smoothing } from "./tab-audio-host.mjs";

import { binding_audio_tracks as $host_audio_tracks } from "./tab-audio-host.mjs";

import { binding_choose as $host_choose } from "./tab-audio-host.mjs";

import { binding_click as $host_click } from "./tab-audio-host.mjs";

import { binding_close_context as $host_close_context } from "./tab-audio-host.mjs";

import { binding_connect as $host_connect } from "./tab-audio-host.mjs";

import { binding_create_stage as $host_create_stage } from "./tab-audio-host.mjs";

import { binding_disabled as $host_disabled } from "./tab-audio-host.mjs";

import { binding_disconnected as $host_disconnected } from "./tab-audio-host.mjs";

import { binding_error_named as $host_error_named } from "./tab-audio-host.mjs";

import { binding_find as $host_find } from "./tab-audio-host.mjs";

import { binding_hidden as $host_hidden } from "./tab-audio-host.mjs";

import { binding_is_live as $host_is_live } from "./tab-audio-host.mjs";

import { binding_is_tab as $host_is_tab } from "./tab-audio-host.mjs";

import { binding_item as $host_item } from "./tab-audio-host.mjs";

import { binding_length as $host_length } from "./tab-audio-host.mjs";

import { binding_listen_ended as $host_listen_ended } from "./tab-audio-host.mjs";

import { binding_load as $host_load } from "./tab-audio-host.mjs";

import { binding_new_analyser as $host_new_analyser } from "./tab-audio-host.mjs";

import { binding_new_context as $host_new_context } from "./tab-audio-host.mjs";

import { binding_new_source as $host_new_source } from "./tab-audio-host.mjs";

import { binding_pagehide as $host_pagehide } from "./tab-audio-host.mjs";

import { binding_release as $host_release } from "./tab-audio-host.mjs";

import { binding_remove_listener as $host_remove_listener } from "./tab-audio-host.mjs";

import { binding_request_frame as $host_request_frame } from "./tab-audio-host.mjs";

import { binding_resume as $host_resume } from "./tab-audio-host.mjs";

import { binding_settings as $host_settings } from "./tab-audio-host.mjs";

import { binding_stage_update as $host_stage_update } from "./tab-audio-host.mjs";

import { binding_stop_track as $host_stop_track } from "./tab-audio-host.mjs";

import { binding_store as $host_store } from "./tab-audio-host.mjs";

import { binding_supports_audio as $host_supports_audio } from "./tab-audio-host.mjs";

import { binding_supports_picker as $host_supports_picker } from "./tab-audio-host.mjs";

import { binding_text as $host_text } from "./tab-audio-host.mjs";

import { binding_video_tracks as $host_video_tracks } from "./tab-audio-host.mjs";

function $u32(value) {
  if (!Number.isInteger(value) || value < 0 || value > 0xffffffff) {
    throw new RangeError("Expected a Rust u32");
  }
}

function $f77(v1) {
  let v0, v2;
  v2 = v1;
  v0 = ((v2 & 3) >>> 0);
  return v0;
}

function $f78(v1) {
  let v0, v2;
  v2 = v1;
  v0 = ((v2 & 4294967292) >>> 0);
  return v0;
}

function $f79(v1, v2, v3) {
  let v0, v4, v5, v6, v7, v8, v9, v10, v11, v12;
  v5 = $host_load(1);
  v6 = v1;
  v4 = $host_text(v5, v6);
  v8 = $host_load(2);
  v9 = v2;
  v7 = $host_text(v8, v9);
  v11 = $host_load(1);
  v12 = v3;
  v10 = $host_disabled(v11, v12);
  v0 = undefined;
  return v0;
}

function $f80(v1) {
  let v0, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18;
  v2 = 0;
  v4 = v1;
  v3 = $host_length(v4);
  $loop0: while (true) {
    v6 = v2;
    v7 = v3;
    v5 = v6 !== v7;
    if (v5) {
      v9 = v1;
      v10 = v2;
      v8 = $host_item(v9, v10);
      v12 = v8;
      v11 = $host_stop_track(v12);
      v14 = v8;
      v13 = $host_release(v14);
      v16 = v2;
      v15 = (v16 + 1 >>> 0);
      v2 = v15;
      continue $loop0;
    } else {
      break $loop0;
    }
  }
  v18 = v1;
  v17 = $host_release(v18);
  v0 = undefined;
  return v0;
}

function $f81(v1) {
  let v0, v2, v3, v4, v5, v6;
  v4 = v1;
  v3 = $host_all_tracks(v4);
  v2 = $f80(v3);
  v6 = v1;
  v5 = $host_release(v6);
  v0 = undefined;
  return v0;
}

function $f82(v1) {
  let v0, v2, v3, v4, v5, v6;
  v4 = v1;
  v3 = $host_load(v4);
  v2 = $host_release(v3);
  v6 = v1;
  v5 = $host_store(v6, 0);
  v0 = undefined;
  return v0;
}

function $f83(v1, v2) {
  let v0, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30;
  v6 = v1;
  v5 = $f78(v6);
  v4 = (v5 + 4 >>> 0);
  v3 = $host_store(0, v4);
  v8 = $host_load(10);
  v7 = $host_remove_listener(v8);
  v9 = $host_store(10, 0);
  v11 = $host_load(5);
  v10 = $f81(v11);
  v12 = $host_store(5, 0);
  v13 = $f82(6);
  v15 = $host_load(8);
  v14 = $host_disconnected(v15);
  v17 = $host_load(9);
  v16 = $host_disconnected(v17);
  v19 = $host_load(4);
  v18 = $host_stage_update(v19, 0, false);
  v21 = $host_load(3);
  v20 = $host_hidden(v21, true);
  v22 = $f82(8);
  v23 = $f82(9);
  v25 = $host_load(7);
  v24 = $host_close_context(v25);
  v26 = $f82(7);
  v29 = "Share tab audio";
  v28 = v29;
  v30 = v2;
  v27 = $f79(v28, v30, false);
  v0 = undefined;
  return v0;
}

function $f84() {
  let v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37;
  v4 = "#share-tab";
  v3 = v4;
  v2 = $host_find(v3);
  v1 = $host_store(1, v2);
  v8 = "#tab-audio-status";
  v7 = v8;
  v6 = $host_find(v7);
  v5 = $host_store(2, v6);
  v12 = "#tab-spectrum-panel";
  v11 = v12;
  v10 = $host_find(v11);
  v9 = $host_store(3, v10);
  v13 = $host_supports_picker();
  if (v13) {
    v14 = $host_supports_audio();
    if (v14) {
      v17 = "#tab-spectrum";
      v16 = v17;
      v15 = $host_find(v16);
      v20 = v15;
      v19 = $host_create_stage(v20);
      v18 = $host_store(4, v19);
      v22 = v15;
      v21 = $host_release(v22);
      v25 = $host_load(1);
      v24 = $host_click(v25);
      v23 = $host_release(v24);
      v27 = $host_pagehide();
      v26 = $host_release(v27);
      v30 = "Share tab audio";
      v29 = v30;
      v32 = "See a live spectrum without recording the tab.";
      v31 = v32;
      v28 = $f79(v29, v31, false);
      v0 = undefined;
      return v0;
    } else {
    }
  } else {
  }
  v35 = "Share tab audio";
  v34 = v35;
  v37 = "Tab audio needs a supported desktop browser. You can still add audio files.";
  v36 = v37;
  v33 = $f79(v34, v36, true);
  v0 = undefined;
  return v0;
}

function $f85() {
  let v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23;
  v1 = $host_load(0);
  v4 = v1;
  v3 = $f77(v4);
  v2 = v3 === 0;
  if (v2) {
  } else {
    v19 = v1;
    v18 = $f77(v19);
    v17 = ((v18 & 2) >>> 0);
    v16 = v17 !== 0;
    if (v16) {
      v21 = v1;
      v23 = "Tab sharing stopped.";
      v22 = v23;
      v20 = $f83(v21, v22);
      v0 = undefined;
    } else {
      v0 = undefined;
    }
    return v0;
  }
  v7 = v1;
  v6 = ((v7 | 1) >>> 0);
  v5 = $host_store(0, v6);
  v10 = "Share tab audio";
  v9 = v10;
  v12 = "Choose a browser tab and turn on tab audio.";
  v11 = v12;
  v8 = $f79(v9, v11, true);
  v15 = v1;
  v14 = $f78(v15);
  v13 = $host_choose(v14);
  v0 = undefined;
  return v0;
}

function $f86() {
  let v0, v1, v2, v3, v4, v5, v6, v7, v8;
  v1 = $host_load(0);
  v4 = v1;
  v3 = $f77(v4);
  v2 = v3 !== 0;
  if (v2) {
  } else {
    v0 = undefined;
    return v0;
  }
  v6 = v1;
  v8 = "Tab sharing stopped.";
  v7 = v8;
  v5 = $f83(v6, v7);
  v0 = undefined;
  return v0;
}

function $f87(v1, v2) {
  $u32(v1);
  $u32(v2);
  let v0, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72, v73, v74, v75, v76, v77, v78, v79, v80, v81, v82, v83, v84, v85, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105;
  v3 = $host_load(0);
  v6 = v3;
  v5 = $f77(v6);
  v4 = v5 !== 1;
  if (v4) {
    v12 = v2;
    v11 = $f81(v12);
    v0 = undefined;
  } else {
    v9 = v3;
    v8 = $f78(v9);
    v10 = v1;
    v7 = v8 !== v10;
    if (v7) {
      v12 = v2;
      v11 = $f81(v12);
      v0 = undefined;
    } else {
      v14 = v2;
      v13 = $host_store(5, v14);
      v16 = v2;
      v15 = $host_video_tracks(v16);
      v17 = false;
      v20 = v15;
      v19 = $host_length(v20);
      v18 = v19 === 1;
      if (v18) {
        v22 = v15;
        v21 = $host_item(v22, 0);
        v24 = v21;
        v23 = $host_settings(v24);
        v26 = v23;
        v25 = $host_is_tab(v26);
        v17 = v25;
        v28 = v23;
        v27 = $host_release(v28);
        v30 = v21;
        v29 = $host_release(v30);
      } else {
      }
      v32 = v15;
      v31 = $f80(v32);
      v33 = v17;
      if (v33) {
        v39 = v2;
        v38 = $host_audio_tracks(v39);
        v40 = 0;
        v43 = v38;
        v42 = $host_length(v43);
        v41 = v42 === 1;
        if (v41) {
          v45 = v38;
          v44 = $host_item(v45, 0);
          v40 = v44;
        } else {
        }
        v47 = v38;
        v46 = $host_release(v47);
        v49 = v40;
        v48 = $host_store(6, v49);
        v51 = v40;
        v50 = $host_is_live(v51);
        if (v50) {
          v58 = v1;
          v57 = ((v58 | 2) >>> 0);
          v56 = $host_store(0, v57);
          v61 = "Stop sharing";
          v60 = v61;
          v63 = "Starting tab audio…";
          v62 = v63;
          v59 = $f79(v60, v62, false);
          v64 = $host_new_context();
          v66 = v64;
          v65 = $host_store(7, v66);
          v68 = v64;
          v69 = v2;
          v67 = $host_new_source(v68, v69);
          v71 = v67;
          v70 = $host_store(8, v71);
          v73 = v64;
          v72 = $host_new_analyser(v73);
          v75 = v72;
          v74 = $host_store(9, v75);
          v77 = v67;
          v76 = v77 === 0;
          if (v76) {
            v81 = v3;
            v83 = "Could not start tab audio. Try sharing a tab with audio.";
            v82 = v83;
            v80 = $f83(v81, v82);
            v0 = undefined;
          } else {
            v79 = v72;
            v78 = v79 === 0;
            if (v78) {
              v81 = v3;
              v83 = "Could not start tab audio. Try sharing a tab with audio.";
              v82 = v83;
              v80 = $f83(v81, v82);
              v0 = undefined;
            } else {
              v85 = v72;
              v84 = $host_analyser_fft(v85, 1024);
              v87 = v72;
              v86 = $host_analyser_smoothing(v87, 0.62);
              v89 = v67;
              v90 = v72;
              v88 = $host_connect(v89, v90);
              v92 = v88;
              v91 = v92 === 0;
              if (v91) {
              } else {
                v98 = v88;
                v97 = $host_release(v98);
                v101 = v40;
                v102 = v1;
                v100 = $host_listen_ended(v101, v102);
                v99 = $host_store(10, v100);
                v104 = v64;
                v105 = v1;
                v103 = $host_resume(v104, v105);
                v0 = undefined;
                return v0;
              }
              v94 = v3;
              v96 = "Could not start tab audio. Try sharing a tab with audio.";
              v95 = v96;
              v93 = $f83(v94, v95);
              v0 = undefined;
            }
          }
        } else {
          v53 = v3;
          v55 = "No tab audio was shared. Use a browser that supports tab audio and turn it on in the sharing picker.";
          v54 = v55;
          v52 = $f83(v53, v54);
          v0 = undefined;
        }
      } else {
        v35 = v3;
        v37 = "Choose a browser tab, not a window or screen.";
        v36 = v37;
        v34 = $f83(v35, v36);
        v0 = undefined;
      }
    }
  }
  return v0;
}

function $f88(v1) {
  $u32(v1);
  let v0, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27;
  v2 = $host_load(0);
  v5 = v2;
  v4 = $f77(v5);
  v3 = v4 !== 2;
  if (v3) {
  } else {
    v8 = v2;
    v7 = $f78(v8);
    v9 = v1;
    v6 = v7 !== v9;
    if (v6) {
    } else {
      v11 = $host_load(6);
      v10 = $host_is_live(v11);
      if (v10) {
        v14 = v1;
        v13 = ((v14 | 3) >>> 0);
        v12 = $host_store(0, v13);
        v16 = $host_load(3);
        v15 = $host_hidden(v16, false);
        v19 = "Stop sharing";
        v18 = v19;
        v21 = "Live tab audio. Nothing is recorded or added to the mix.";
        v20 = v21;
        v17 = $f79(v18, v20, false);
        v23 = v1;
        v22 = $f89(v23);
        v0 = undefined;
      } else {
        v25 = v2;
        v27 = "Tab sharing stopped.";
        v26 = v27;
        v24 = $f83(v25, v26);
        v0 = undefined;
      }
      return v0;
    }
  }
  v0 = undefined;
  return v0;
}

function $f89(v1) {
  $u32(v1);
  let v0, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14;
  v2 = $host_load(0);
  v5 = v2;
  v4 = $f77(v5);
  v3 = v4 === 3;
  if (v3) {
    v8 = v2;
    v7 = $f78(v8);
    v9 = v1;
    v6 = v7 === v9;
    if (v6) {
      v11 = $host_load(4);
      v12 = $host_load(9);
      v10 = $host_stage_update(v11, v12, true);
      v14 = v1;
      v13 = $host_request_frame(v14);
      v0 = undefined;
      return v0;
    } else {
    }
  } else {
  }
  v0 = undefined;
  return v0;
}

function $f90(v1) {
  $u32(v1);
  let v0, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14;
  v2 = $host_load(0);
  v6 = v2;
  v5 = $f77(v6);
  v4 = ((v5 & 2) >>> 0);
  v3 = v4 !== 0;
  if (v3) {
    v9 = v2;
    v8 = $f78(v9);
    v10 = v1;
    v7 = v8 === v10;
    if (v7) {
      v12 = v2;
      v14 = "Tab sharing stopped.";
      v13 = v14;
      v11 = $f83(v12, v13);
      v0 = undefined;
      return v0;
    } else {
    }
  } else {
  }
  v0 = undefined;
  return v0;
}

function $f91(v1, v2) {
  $u32(v1);
  $u32(v2);
  let v0, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32;
  v3 = $host_load(0);
  v7 = v3;
  v6 = $f77(v7);
  v5 = v6 === 1;
  if (v5) {
    v9 = v2;
    v11 = "NotAllowedError";
    v10 = v11;
    v8 = $host_error_named(v9, v10);
    if (v8) {
      v4 = true;
    } else {
      v12 = v2;
      v14 = "AbortError";
      v13 = v14;
      v4 = $host_error_named(v12, v13);
    }
  } else {
    v4 = false;
  }
  v16 = v2;
  v15 = $host_release(v16);
  v19 = v3;
  v18 = $f77(v19);
  v17 = v18 === 0;
  if (v17) {
  } else {
    v22 = v3;
    v21 = $f78(v22);
    v23 = v1;
    v20 = v21 !== v23;
    if (v20) {
    } else {
      v24 = v4;
      if (v24) {
        v26 = v3;
        v28 = "No tab shared.";
        v27 = v28;
        v25 = $f83(v26, v27);
        v0 = undefined;
      } else {
        v30 = v3;
        v32 = "Could not start tab audio. Try sharing a tab with audio.";
        v31 = v32;
        v29 = $f83(v30, v31);
        v0 = undefined;
      }
      return v0;
    }
  }
  v0 = undefined;
  return v0;
}

export { $f84 as mount, $f85 as toggle, $f86 as cancel, $f87 as picked, $f88 as resumed, $f89 as frame, $f90 as ended, $f91 as failed };
