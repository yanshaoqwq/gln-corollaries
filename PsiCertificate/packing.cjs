// Separate integral in the README. No zero ordinates enter this calculation.
'use strict'

const assert = require('node:assert/strict')
const {
  D, abs, mag, ball, units, hi, lo, I, one, zero, add, sub, scale, by, q, mul,
  sqrt, log, factorial
} = require('./intervals.cjs')

const seriesAllowance = D / 10n ** 15n
const omitted = D / 10n ** 10n

// Best sum on a line of indices, with selected indices at least three apart.
function separatedMaximum(weights) {
  let a = 0n, b = 0n, c = 0n
  for (const w of weights) {
    const include = a + w
    a = b
    b = c
    if (include > c) c = include
  }
  return c
}

// At r = (2i+1)/2000 use the power series for J_k(r), k = 0,...,40.
function cell(i) {
  const p = BigInt(2 * i + 1)
  assert(0n < p && p < 32000n)
  let leading = one
  const weights = []
  for (let k = 0; k <= 40; k++) {
    if (k > 0) leading = scale(leading, p, 4000 * k)
    let sum = leading, term = leading
    for (let j = 1; j <= 80; j++) {
      term = scale(term, -p * p, 16000000 * j * (k + j))
      sum = add(sum, term)
      // Subsequent ratios are <= 64/(j+1)^2. The first omitted
      // magnitude, hence the alternating remainder, is <= mag(term).
      if (j >= 9 && sum.e + mag(term) < seriesAllowance) break
    }
    assert(sum.e + mag(term) < seriesAllowance, 'packing series at ' + [i, k])
    weights.push(abs(sum.v) + seriesAllowance + D / 2000n)
  }
  const bothSigns = weights.slice(1).reverse().concat(weights)
  return ball(separatedMaximum(bothSigns) + omitted)
}

function certifyPacking() {
  // Sum of omitted orders is <= 2 * 8^41 / (41! (1-8/42)).
  assert(2n * 8n ** 41n * 42n * D < factorial(41) * 34n * omitted)
  let total = zero
  for (let i = 500; i < 16000; i++) {
    const mass = q(1000, i * (i + 1))
    total = add(total, mul(log(cell(i)), mass))
  }
  assert(hi(total) < units('-0.09789'))

  // On [0,1/2], a set omitting 0 gets at most 1/4 + 2/32
  // from indices -2,...,2. Including 0 excludes the other four.
  const withoutZero = add(q(1, 4), q(2, 32))
  assert(hi(withoutZero) < lo(q(15, 16)))
  const deficit = sub(sub(q(1, 4), q(1, 256)), q(1, 45))
  assert(lo(deficit) > units('0.22'))

  // For r >= 16 divide the Parseval bound and tail by sqrt(r).
  const main = sqrt(add(q(4, 3), q(1, 16)))
  const tail = q(2n * 68n ** 32n, 4n * 32n * 100n ** 31n)
  assert(hi(add(main, tail)) < units('1.2'))
  const large = by(add(log(q(48, 10)), q(1, 2)), 16)
  assert(hi(large) < units('0.13'))
  assert(hi(add(sub(total, q(11, 100)), large)) < units('-0.07789'))
  console.log('15500 cells, compact integral < -0.09789, full integral < -0.07789')
  return total
}

module.exports = { separatedMaximum, certifyPacking }
