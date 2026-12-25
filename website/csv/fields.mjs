import { normalize, report } from "./contract.mjs";

export function inspect(scan, bytes, size = 4096) {
  const data = new TextEncoder().encode(normalize(bytes, size));
  const decoder = new TextDecoder("utf-8", { ignoreBOM: true });
  const rows = [],
    issues = [];
  let row = [],
    start = 0,
    state = 0,
    malformed = false;

  function issue(code) {
    if (!malformed) issues.push({ row: rows.length + 1, code });
    malformed = true;
  }
  function field(end, newline) {
    let text = decoder.decode(data.subarray(start, end));
    if (!malformed && text.startsWith('"')) text = text.slice(1, -1).replaceAll('""', '"');
    row.push(text);
    malformed = false;
    start = end + 1;
    if (newline) {
      rows.push(row);
      row = [];
    }
  }
  for (let base = 0; base < data.length; base += size) {
    const chunk = data.subarray(base, base + size);
    let at = 0;
    while (at < chunk.length) {
      const event = scan(chunk, at, state);
      at = event.end;
      state = event.state;
      if (event.kind === 1 || event.kind === 2) field(base + at - 1, event.kind === 2);
      if (event.kind === 3) issue("StrayQuote");
      if (event.kind === 4) issue("InvalidQuotes");
    }
  }
  if (state === 2) issue("MissingQuotes");
  if (start < data.length || row.length) field(data.length, true);
  return report(rows, issues);
}
