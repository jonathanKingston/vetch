// Stock Aeneas modes for the frozen record programs. The caller selects
// the mode before extraction. There is no retry through a different route.
const flat = {mode: '--live-products'};
const fields = {...flat, target: true};
const store = {mode: '--live-record-updates', target: true};
const pair = {
  target: true, mode: '--live-pair-updates', flags: ['--live-pair-updates'], field: 'live_aeneas_pair'
};
export const profiles = {
  isolated: {
    records_0: {name: 'a', ...flat},
    records_1: {name: 'sum', ...fields},
    records_2: {name: 'conditional', ...fields},
    records_3: {name: 'borrowed', ...flat},
    records_4: {name: 'change', ...store},
    records_5: {name: 'swap', ...store},
    records_6: {name: 'create'},
    records_7: {name: 'nested', ...fields},
    records_8: {name: 'fresh', ...fields},
    records_9: {name: 'identity', ...fields},
    records_10: {name: 'owned', ...store},
    records_11: {name: 'add_one', ...pair}
  },
  extra: {
    complex_one: {name: 'one', ...fields},
    complex_flip: {name: 'flip', ...store},
    complex_by_ref: {name: 'by_ref', ...fields},
    complex_toggle: {name: 'toggle', ...pair},
    complex_addr: {name: 'addr', ...store},
    complex_inc: {name: 'inc', ...store, flags: ['--wrapping-stores']}
  }
};
