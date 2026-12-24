import sjcl from '../out/sjcl.mjs';

export default function stanford(message, key) {
  const { toBits, fromBits } = sjcl.codec.bytes;
  const bits = toBits(message);
  const result = key === undefined ? sjcl.hash.sha256.hash(bits)
    : new sjcl.misc.hmac(toBits(key), sjcl.hash.sha256).mac(bits);
  return Uint8Array.from(fromBits(result));
}
