// Shared ABI for Wasm and Binaryen's JS translation. Re-read after growth.
export default function bind({ memory, buffer, run }) {
  const offset = buffer();
  return (message, key) => {
    const k = key?.length ?? 0;
    if (k > 256 || message.length > 1_000_000) throw RangeError('fixture exceeds buffer');
    const data = new Uint8Array(memory.buffer, offset, k + message.length);
    if (key) data.set(key);
    data.set(message, k);
    run(Number(key !== undefined), k, message.length);
    return new Uint8Array(memory.buffer, offset, 32).slice();
  };
}
