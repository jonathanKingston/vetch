export function low_pass(sample, previous, amount) {
  const f = Math.fround;
  return f(previous + f(amount * f(sample - previous)));
}
