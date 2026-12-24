import assert from 'node:assert/strict';
import {resolve} from 'node:path';
import {compareCommands} from './command_driver.mjs';
import {emit} from './emit.mjs';
import {profiles as records} from './records.mjs';
import {profiles as sequences} from './sequences.mjs';
import {profiles as sums} from './sums.mjs';
import {profiles as words} from './words.mjs';
import {profiles as texts} from './texts.mjs';
import {profiles as companions} from './companions.mjs';
import {profiles as joined} from './joined.mjs';
import {profiles as replace_module} from './replace_module.mjs';
import {profiles as pairs} from './pairs.mjs';
import {profiles as views} from './views.mjs';
import {profiles as slices, inputs as sliceInputs} from './slices.mjs';
import {profiles as flow, inputs as flowInputs} from './flow.mjs';
import {profiles as tables, tables as tableInputs} from './tables.mjs';
import {profiles as sections} from './sections.mjs';

assert.equal(process.argv.length, 7, 'expected SUITE BUNDLE CLEAN_BUILD LLBC_INVENTORY NEW_DIRECTORY');
const suite = process.argv[2];
const suites = {records, sequences, sums, words, texts, companions, joined, replace_module, pairs, views, sections, tables, flow, slices};
assert(Object.hasOwn(suites, suite), suite);
const profiles = suites[suite];
const [bundle, build, inventory, out] = process.argv.slice(3).map(p => resolve(p));
const expected = {
  slices: {
    sources: 7, commands: 20, comparisons: {audit: 212},
    summary: {audit: {additionalCalls: 0, histories: 78, cuts: 430}}
  },
  flow: {
    sources: 7, commands: 28, comparisons: {audit: 2784}, summary: {}
  },
  tables: {
    sources: 10, commands: 40, comparisons: {audit: 1524}, summary: {}
  },
  sections: {
    sources: 2, commands: 6, comparisons: {modules: 60},
    summary: {modules: {additionalCalls: 0, histories: 141, cuts: 1122}}
  },
  views: {
    sources: 1, commands: 3, comparisons: {modules: 21}, summary: {}
  },
  pairs: {
    sources: 8, commands: 24, comparisons: {modules: 76},
    summary: {modules: {additionalCalls: 0, histories: 150, cuts: 1396}}
  },
  replace_module: {
    sources: 1, commands: 3, comparisons: {modules: 12}, summary: {}
  },
  joined: {
    sources: 21, commands: 63, comparisons: {modules: 228},
    summary: {modules: {additionalCalls: 0, histories: 192, cuts: 1528}}
  },
  companions: {
    sources: 13, commands: 39, comparisons: {modules: 144},
    summary: {modules: {additionalCalls: 0, histories: 60, cuts: 496}}
  },
  texts: {
    sources: 8, commands: 8, comparisons: {isolated: 9, extra: 15}, summary: {}
  },
  words: {
    sources: 9, commands: 16, comparisons: {isolated: 26, extra: 30}, summary: {}
  },
  sums: {
    sources: 12, commands: 13, comparisons: {isolated: 24, extra: 11},
    summary: {
      isolated: {additionalCalls: 0, histories: 18, cuts: 138},
      extra: {additionalCalls: 0, histories: 21, cuts: 120}
    }
  },
  sequences: {
    sources: 20, commands: 22, comparisons: {isolated: 22, extra: 29},
    summary: {
      isolated: {additionalCalls: 0, histories: 30, cuts: 154},
      extra: {additionalCalls: 0, histories: 69, cuts: 538}
    }
  },
  records: {
    sources: 18, commands: 19, comparisons: {isolated: 17, extra: 13},
    summary: {
      isolated: {additionalCalls: 0, histories: 66, cuts: 846},
      extra: {additionalCalls: 0, histories: 36, cuts: 354}
    }
  }
};
await compareCommands({suite, profiles, bundle, build, inventory, out, expected: expected[suite], compile: emit,
  inputs: {audit: {tables: tableInputs, flow: flowInputs, slices: sliceInputs}[suite]}});
