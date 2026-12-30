// Scalar inequalities in the sign test. Every decimal comparison uses integers.
'use strict'

const assert = require('node:assert/strict')
const {
  D, units, lo, hi, I, zero, one, two, add, sub, neg, times, by, q,
  mul, div, sq, sqrt, factorial, pi, log, exp
} = require('./intervals.cjs')

const b = q(13, 1000), h = q(21, 1000), d = q(1, 100)
const normal = mul(d, sqrt(div(two, pi)))

function checkTail() {
  // G(100) bounds Euler's constant from above.
  let harmonic = zero
  for (let j = 1; j <= 100; j++) harmonic = add(harmonic, q(1, j))
  const G = add(sub(sub(harmonic, log(I(100))), q(1, 200)), q(1, 120000))
  assert(hi(G) < units('0.578'))
  const log4pi = log(times(pi, 4))
  assert(lo(log4pi) > units('2.53'))
  assert(hi(sub(add(two, G), log4pi)) < units('0.048'))

  // Beyond 480 the multiplier sqrt(t^2+1/4) exp(-b^2 t^2/2) decreases.
  const radius2 = add(I(480 * 480), q(1, 4))
  assert(lo(mul(sq(b), radius2)) > D)
  assert(hi(mul(q(48, 1000), sqrt(radius2))) < 24n * D)
  return times(exp(neg(by(sq(times(b, 480)), 2))), 24)
}

function checkResonances() {
  // Inner square. Each tail is bounded by 2 r^81/(1-r) with
  // r = (2.72)(0.85)(12)/81. Telescope the 100 truncated factors.
  const a = 272n * 85n * 12n, c = 100n * 100n * 81n
  const E = 10n ** 36n
  assert(0n < a && a < c)
  assert(2n * a ** 81n * E < (c - a) * c ** 80n)
  assert(100n * (E + 1n) ** 99n * D < E ** 100n)

  // Beyond the charged blocks, k >= 2R and k >= 41.
  // The two geometric tails together cost < 20 millionths.
  const base = 272n / 4n
  assert(2n * base ** 41n * 1000000n < 20n * (100n - base) * 100n ** 40n)
}

function checkHermite() {
  // The double integrand has a partial derivative bound
  // 2 sqrt(33!!) (1+d^2)^9 / 17. The single one uses the 16th moment.
  const C = 400000000n
  const a = 10001n, c = 10000n
  assert(4n * factorial(33, 2) * a ** 18n < C * C * 17n ** 2n * c ** 18n)
  assert(factorial(15, 2) * a ** 8n < C * c ** 8n)
  const choose = factorial(16) / factorial(8) ** 2n
  assert.equal(choose, 12870n)
  const panel = q(C * 3n ** 17n, 2n ** 17n * factorial(16) * 17n * choose ** 2n)
  assert(hi(times(panel, 2 * 8 * 12)) < units('0.0000001'))
  assert(hi(times(panel, 8)) < units('0.0000001'))
  assert(lo(pi) > D && hi(normal) < D)
}

function checkSignInequality() {
  assert(hi(sqrt(div(two, pi))) < units('0.8'))
  assert(lo(exp(q(-32, 100))) > units('0.72'))
  // For r^2 <= 2 the tangent gives a gap >=
  // 1.08(1.32 - r^2/2) + r^2 - 1 - 0.8r. Check the discriminant.
  const constant = sub(mul(q(108, 100), q(132, 100)), one)
  const quadratic = sub(one, q(108, 200))
  assert(lo(quadratic) > 0n)
  assert(lo(times(mul(constant, quadratic), 4)) > hi(sq(q(8, 10))))
}

function checkFourierErrors(epsilon, middleP, middleQ) {
  // Remove strips of width delta. On their complement use the
  // pointwise error 2/D and integral log(12/delta)^2 < 27^2.
  const delta = q(1, 10n ** 10n)
  assert(hi(log(div(I(12), delta))) < units('27'))
  const strips = times(delta, 2 * 12 * 4)
  const bulk = q(2 * 27 * 27, D)
  assert(hi(div(add(strips, bulk), sq(pi))) < units('0.0000001'))
  assert(hi(times(normal, 12)) < D) // Q on [0,12] costs < 1/D

  const cutoff = I(650)
  const factor = div(I(4), sq(pi))
  const logRange = log(by(cutoff, 12))
  const inner = add(one, log(div(cutoff, epsilon)))
  const p = mul(mul(factor, epsilon), mul(logRange, inner))
  const r = times(mul(normal, epsilon), 650 - 12)
  assert(hi(p) < lo(middleP) && hi(r) < lo(middleQ))

  // Integrate s exp(-d^2 s^2/2) exactly in each tail.
  const z = exp(neg(by(sq(mul(d, cutoff)), 2)))
  const pTail = div(mul(mul(factor, add(one, log(cutoff))), z), sq(mul(d, cutoff)))
  const qTail = div(mul(normal, z), mul(sq(d), cutoff))
  assert(hi(pTail) < units('0.00000001') && hi(qTail) < units('0.00000001'))
}

function signBound(P, Q, rms) {
  return sub(sub(P, by(times(Q, 3), 2)), sq(div(rms, d)))
}

function certifyConclusion(Pstar, Qstar, rms, worst, first) {
  checkHermite()
  checkSignInequality()
  // Allow 10^-7 each for the inner comparison and the Gauss rule,
  // and 10^-8 for the Gaussian tail, in either integral.
  const allowance = q(21, 10n ** 8n)
  const pError = q(320, 1000000), qError = q(51, 1000000)
  assert(worst < units('0.00001') && hi(rms) < units('0.00080'))
  checkFourierErrors(q(1, 100000), pError, qError)
  assert(lo(Pstar) > units('0.217') && hi(Qstar) < units('0.00961'))
  assert(lo(sub(q(217, 1000), add(pError, allowance))) > units('0.2166'))
  assert(hi(add(q(961, 100000), add(qError, allowance))) < units('0.00967'))
  const lower = signBound(q(2166, 10000), q(967, 100000), q(8, 10000))
  assert.equal(lo(lower), units('0.195695'))
  assert(lo(div(lower, h)) > units('9.3188'))
  assert(hi(div(times(first, 2), pi)) < units('9.30'))
  console.log('2 gamma_1 / pi < 9.30')
  console.log('Under the stated inputs, P > 0.2166, Q < 0.00967')
  console.log('Opposite-sign probability > 0.195695, ratio > 9.3188')

  // Keep a few more digits to quantify the margin.
  const pTight = q(230, 1000000), qTight = q(37, 1000000)
  assert(worst < units('0.00000724') && hi(rms) < units('0.000795788'))
  checkFourierErrors(q(724, 100000000), pTight, qTight)
  assert(lo(Pstar) > units('0.21707379') && hi(Qstar) < units('0.009600651'))
  const P = sub(q(21707379, 100000000), add(pTight, allowance))
  const Q = add(q(9600651, 1000000000), add(qTight, allowance))
  const improved = signBound(P, Q, q(795788, 1000000000))
  assert(lo(improved) > units('0.196054'))
  assert(lo(div(improved, h)) > units('9.3359'))
  console.log('With tighter margins, probability > 0.196054, ratio > 9.3359')
}

module.exports = { b, h, d, normal, checkTail, checkResonances, certifyConclusion }
