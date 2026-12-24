// A checked string replacement and an independent arithmetic root.
// Every selection authenticates the same original Pattern call, even
// when only the independent function is exported.
import {companion} from './companions.mjs';
import {profiles as texts} from './texts.mjs';

export const profiles = {modules: {with_text_change: companion(texts.extra.text_change)}};
