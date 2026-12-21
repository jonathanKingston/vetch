import assert from 'node:assert/strict';
import {join, resolve} from 'node:path';
import {hash, load, save} from '../../cli_parity/checks.mjs';
import {profiles} from './sections.mjs';
import {checkSections} from './section_check.mjs';

assert.equal(process.argv.length, 5, 'expected CLEAN_BUILD MODULE_RUN NEW_DIRECTORY');
const [build, work, out] = process.argv.slice(2).map(p => resolve(p));
const path = join(work, 'sections.json');
const emitter = join(build, 'target/debug/scalar-unit-emit');
const results = checkSections({report: load(path), profiles, work, emitter, out});
save(join(out, 'report.json'), {comparison: hash(path), results, complete: true});
