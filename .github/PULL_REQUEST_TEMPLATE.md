## Change

Describe the concrete behavior changed and the roadmap milestone addressed.

## Rust constructs accepted

List new constructs, or state that the accepted subset is unchanged.

## Behavior proved in Lean

Name the checked properties and their assumptions; distinguish new proofs from
existing proofs exercised by this PR. New feature functions must be certified by
the Lean checker (`tools/certify_aeneas_units.py`); paste the output of
`python3 tools/proof_coverage.py`. See [CI](../docs/ci.md), "Lean proof coverage".

## Behavior tested

Record the commands/results and relevant native, JavaScript, and browser cases.

## Cases rejected

Record unsupported or malformed cases and how rejection was checked.
