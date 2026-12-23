import { sha256, hmac256 } from '../out/portable.mjs';

// The compiler accepts arrays of u32. Keep the comparison byte-oriented.
export default function vetch(message, key) {
  const bytes = Array.from(message);
  const result = key === undefined ? sha256(bytes) : hmac256(Array.from(key), bytes);
  if (result.length !== 32 || result.some(x => !Number.isInteger(x) || x < 0 || x > 255))
    throw Error('invalid byte from emitted module');
  return Uint8Array.from(result);
}
