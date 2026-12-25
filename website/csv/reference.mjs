import Papa from "papaparse";
import { normalize, report } from "./contract.mjs";

export function run(bytes, size) {
  const text = normalize(bytes, size);
  // Papa strips one BOM too. Preserve any literal U+FEFF after the initial BOM.
  const { data, errors } = Papa.parse(text.startsWith("\uFEFF") ? "\uFEFF" + text : text, {
    delimiter: ",",
    newline: "\n",
    quoteChar: '"',
    escapeChar: '"',
    header: false,
    fastMode: false,
    dynamicTyping: false,
    skipEmptyLines: false,
    comments: false,
    worker: false,
  });
  // A newline inside an unterminated quoted field belongs to that field.
  const last = data.at(-1);
  if (text.endsWith("\n") && last?.length === 1 && last[0] === "") data.pop();
  return report(
    data,
    errors.map(({ row, code }) => ({ row: row + 1, code })),
  );
}
