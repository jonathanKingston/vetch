// Public test-fixture example of HMAC-SHA-256 using the full LLBC digest.
// Not a production cryptographic API or a claim of side-channel resistance.
import { sha256 } from '../out/llbc.mjs';

export function hmacSha256(key, data) {
  if (!(key instanceof Uint8Array) || !(data instanceof Uint8Array)) {
    throw new TypeError('Expected a byte key and byte message');
  }
  const blockKey = key.length > 64 ? sha256(key) : key;
  const padded = (pad, message) => {
    const input = new Uint8Array(64 + message.length);
    for (let i = 0; i < 64; ++i) input[i] = (blockKey[i] ?? 0) ^ pad;
    input.set(message, 64);
    return sha256(input);
  };
  return padded(0x5c, padded(0x36, data));
}
