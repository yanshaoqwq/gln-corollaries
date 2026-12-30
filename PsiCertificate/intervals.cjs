// An interval has center v and radius e in units of 1/D.
'use strict'

const assert = require('node:assert/strict')
const D = 10n ** 32n
const abs = n => n < 0n ? -n : n

function integer(n) {
  if (typeof n === 'bigint') return n
  assert(Number.isSafeInteger(n))
  return BigInt(n)
}

function ceilDiv(a, b) {
  assert(a >= 0n && b > 0n)
  return (a + b - 1n) / b
}

function ball(v, e = 0n) {
  assert(typeof v === 'bigint' && typeof e === 'bigint' && e >= 0n)
  return { v, e }
}

// Exact terminating decimal for thresholds. Reject excess precision.
function units(s) {
  assert(typeof s === 'string' && /^-?[0-9]+(?:\.[0-9]{1,32})?$/.test(s))
  const [a, b = ''] = s.split('.')
  return BigInt(a + b.padEnd(32, '0'))
}

const lo = x => x.v - x.e
const hi = x => x.v + x.e
const mag = x => abs(x.v) + x.e
const I = n => ball(integer(n) * D)
const zero = I(0), one = I(1), two = I(2)
const add = (x, y) => ball(x.v + y.v, x.e + y.e)
const neg = x => ball(-x.v, x.e)
const sub = (x, y) => add(x, neg(y))
function widen(x, e) {
  assert(e >= 0n)
  return ball(x.v, x.e + e)
}

// Enclose (a +/- r) / b in integer units. Include the center residual
// before taking the ceiling. BigInt division truncates toward zero.
function rounded(a, r, b) {
  assert(b !== 0n && r >= 0n)
  const v = a / b
  return ball(v, ceilDiv(abs(a - v * b) + r, abs(b)))
}

function scale(x, numerator, denominator) {
  const n = integer(numerator)
  return rounded(x.v * n, x.e * abs(n), integer(denominator))
}

function times(x, k) {
  const n = integer(k)
  return ball(x.v * n, x.e * abs(n))
}

const by = (x, n) => scale(x, 1, n)
const q = (n, d) => by(I(n), d)

function mul(x, y) {
  const r = abs(x.v) * y.e + abs(y.v) * x.e + x.e * y.e
  return rounded(x.v * y.v, r, D)
}

const sq = x => mul(x, x)

function div(x, y) {
  const gap = abs(y.v) - y.e
  assert(gap > 0n, 'division interval contains zero')
  const v = D * x.v / y.v
  const residual = abs(D * x.v - v * y.v)
  return ball(v, ceilDiv(residual + D * x.e + abs(v) * y.e, gap))
}

function root(a, degree) {
  const k = integer(degree)
  assert(a >= 0n && k >= 2n)
  if (a < 2n) return a
  let x = 1n << ceilDiv(BigInt(a.toString(2).length), k)
  for (;;) {
    const y = ((k - 1n) * x + a / x ** (k - 1n)) / k
    if (y >= x) {
      assert(x ** k <= a && (x + 1n) ** k > a)
      return x
    }
    x = y
  }
}

function sqrt(x) {
  const a = root(lo(x) * D, 2)
  const b = root(hi(x) * D, 2) + 1n
  const v = (a + b) / 2n
  return ball(v, b - v)
}

function factorial(n, step = 1) {
  assert(Number.isSafeInteger(n) && n >= 0 && Number.isSafeInteger(step) && step > 0)
  let f = 1n
  for (let j = n; j > 0; j -= step) f *= BigInt(j)
  return f
}

// Sum exp(1) through 9, then bound the tail by (10/9)/10!.
// Check all three Taylor remainders before using the series.
let partial = 0n
for (let j = 0; j <= 9; j++) partial += factorial(10) / factorial(j)
assert(100n * (9n * partial + 10n) < 272n * 9n * factorial(10))
assert(D * 34n ** 91n < 91n * (10000n - 34n ** 2n) * 100n ** 89n)
assert(D * 32n ** 52n < factorial(52) * 10n ** 52n)
assert(D * 272n < 100n * factorial(37))

function oddSeries(z, sign) {
  // atan for sign -1 and atanh for sign +1.
  assert(mag(z) <= units('0.34'))
  const t = times(sq(z), sign)
  let a = zero
  for (let j = 89; j >= 1; j -= 2) a = add(q(1, j), mul(a, t))
  return widen(mul(a, z), 1n)
}

const pi = sub(times(oddSeries(q(1, 5), -1), 16), times(oddSeries(q(1, 239), -1), 4))
const twoPi = times(pi, 2)
const ln2 = times(oddSeries(q(1, 3), 1), 2)
assert(lo(pi) > units('3.14159') && 7n * hi(pi) < 22n * D)

function log(x) {
  assert(lo(x) > 0n)
  let j = 0
  while (x.v > 2n * D) {
    x = by(x, 2)
    j++
  }
  while (x.v < D) {
    x = times(x, 2)
    j--
  }
  const z = div(sub(x, one), add(x, one))
  return add(times(ln2, j), times(oddSeries(z, 1), 2))
}

function cos(x) {
  const k = (x.v + (x.v >= 0n ? pi.v : -pi.v)) / twoPi.v
  x = sub(x, times(twoPi, k))
  assert(mag(x) <= units('3.2'))
  const a = neg(sq(x))
  let t = one
  for (let j = 50; j > 0; j -= 2) t = add(one, by(mul(t, a), j * (j - 1)))
  return widen(t, 1n)
}

const sin = x => cos(sub(by(pi, 2), x))

function exp(x) {
  const u = by(x, 64)
  assert(mag(u) <= D)
  let a = one
  for (let j = 36; j > 0; j--) a = add(one, by(mul(a, u), j))
  a = widen(a, 1n)
  for (let i = 0; i < 6; i++) a = sq(a)
  return a
}

module.exports = {
  D, abs, ceilDiv, ball, units, lo, hi, mag, I, zero, one, two,
  add, neg, sub, widen, scale, times, by, q, mul, sq, div, root, sqrt,
  factorial, pi, twoPi, log, cos, sin, exp
}
