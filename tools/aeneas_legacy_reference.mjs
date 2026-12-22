// Differential fixtures compare the shared emitter with a separately built
// historical compiler. A missing reference must fail the comparison.
import {join} from 'node:path';

export function legacyReference(bin) {
  return join(bin, 'llbc-emit-js-legacy-reference');
}
