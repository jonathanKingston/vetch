// Selected before extraction. No automatic retries under a different ABI.
function tagged(name, mode, field, target = true) {
  return {name, mode, flags: [mode], field, target};
}
const result = name => tagged(name, '--result-inputs', 'live_aeneas_result_input');
const optional = name => ({
  ...tagged(name, '--option-inputs', 'live_aeneas_option_input'), boundary: 'options'
});
const checked = name => ({
  name, mode: '--checked-words', flags: ['--checked-words'], boundary: 'options'
});

export const profiles = {
  isolated: {
    sums_0: tagged('classify', '--payload-reads', 'aeneas_payload_reads'),
    sums_1: tagged('either', '--payload-outputs', 'aeneas_payload_outputs'),
    sums_2: tagged('pair', '--scalar-results', 'aeneas_scalar_results', false),
    sums_3: result('result'),
    sums_4: optional('optional'),
    sums_5: optional('double'),
    numbers_8: checked('opt_plus'),
    numbers_11: checked('checked_signed')
  },
  extra: {
    complex_flag: result('flag'),
    complex_check: result('check'),
    complex_either: optional('either'),
    signed_oi: optional('oi')
  }
};
