// Zero brackets and the count at height 480. The JSON values are guesses.
'use strict'

const assert = require('node:assert/strict')
const {
  D, abs, ball, units, lo, hi, I, zero, one, add, sub, neg, mul, div,
  q, by, times, sq, sqrt, widen, factorial, pi, twoPi, cos, sin, log
} = require('./intervals.cjs')

const N = 256
const remainder = D / 10n ** 14n

// Generate B_m from sum binom(m+1,j) B_j = 0 for 0 <= j <= m.
// A common denominator 33! suffices. Check every division.
function bernoulli() {
  const den = factorial(33)
  const B = [den]
  for (let m = 1; m <= 32; m++) {
    let sum = 0n
    for (let j = 0; j < m; j++) {
      const a = factorial(m + 1)
      const b = factorial(j) * factorial(m + 1 - j)
      assert.equal(a % b, 0n)
      sum += (a / b) * B[j]
    }
    assert.equal(sum % BigInt(m + 1), 0n)
    B.push(-sum / BigInt(m + 1))
    if (m > 1 && m % 2 === 1) assert.equal(B[m], 0n)
  }
  assert.equal(B[2] * 6n, den)
  assert.equal(B[32] * 510n, -7709321041217n * den)
  return B.map((num, j) => [num, den * factorial(j)])
}

const coeff = bernoulli()
const logs = [null], powers = [null]
for (let j = 1; j <= N; j++) {
  logs.push(log(I(j)))
  powers.push(div(one, sqrt(I(j))))
}

function twiceTheta0(t) {
  return sub(mul(t, sub(log(div(t, twoPi)), one)), by(pi, 4))
}

function checkCount() {
  // Stirling error and the two elementary differences for t >= 13.
  const thetaError = add(add(q(1, 78), by(pi, 156)), q(3, 208))
  assert(hi(thetaError) < units('0.1'))

  // For 1/2 <= sigma <= 2, |t| <= 480, each of the 32 factors
  // in the Euler–Maclaurin remainder has modulus below 482.
  assert(480 * 480 + 33 * 33 < 482 * 482)
  assert(482n * D < 2n * BigInt(N) * lo(pi) * 3n / 10n)
  assert(8n * 16n * 3n ** 32n * D < 63n * 10n ** 32n * remainder)

  // Positivity at the top of the contour by partial summation.
  let partial = zero
  for (let j = 1; j < N; j++) {
    partial = add(partial, mul(powers[j], cos(times(logs[j], 480))))
    assert(lo(partial) > D / 2n, 'partial sum ending at ' + j)
  }
  const corrections = mul(div(I(4), twoPi), q(30, 91))
  const top = by(add(add(q(N, 480), q(1, 2)), corrections), 16)
  assert(hi(top) + remainder < units('0.1'))

  const center = add(one, div(twiceTheta0(I(480)), twoPi))
  assert(lo(center) > units('255.6') && hi(center) < units('255.8'))
  const error = add(q(1, 2), div(thetaError, pi))
  assert(lo(center) - hi(error) > 255n * D && hi(center) + hi(error) < 257n * D)
}

// Real part of exp(i theta0(t)) zeta(1/2 + it), including the remainder.
function rotatedReal(t) {
  const phase = by(twiceTheta0(t), 2)
  const angle = j => sub(phase, mul(t, logs[j]))
  let sum = zero
  for (let j = 1; j < N; j++) sum = add(sum, mul(powers[j], cos(angle(j))))

  // Start with N/(s-1) + 1/2. Accumulate (s)_k/N^k as u + iv.
  const den = add(q(1, 4), sq(t))
  let real = sub(q(1, 2), div(I(N / 2), den))
  let imag = neg(div(times(t, N), den))
  let u = one, v = zero
  for (let k = 1; k <= 31; k++) {
    const sigma = q(2 * k - 1, 2)
    const nextU = by(sub(mul(sigma, u), mul(t, v)), N)
    v = by(add(mul(sigma, v), mul(t, u)), N)
    u = nextU
    if (k % 2 === 1) {
      const [a, b] = coeff[k + 1]
      real = add(real, by(times(u, a), b))
      imag = add(imag, by(times(v, a), b))
    }
  }
  const correction = sub(mul(cos(angle(N)), real), mul(sin(angle(N)), imag))
  return widen(add(sum, mul(powers[N], correction)), remainder)
}

function certifyZeros(candidates = require('./ordinates.json')) {
  assert(Array.isArray(candidates) && candidates.length === 256)
  const unit = D / 10n ** 10n
  let last = 13n * D
  const gamma = candidates.map(t => {
    assert(Number.isSafeInteger(t))
    const x = ball(BigInt(t) * unit, 2n * unit)
    assert(last < lo(x) && hi(x) < 480n * D, 'bracket order or range')
    last = hi(x)
    return x
  })
  assert(hi(gamma[0]) < units('14.135'))
  checkCount()
  for (const [j, x] of gamma.entries()) {
    const a = rotatedReal(ball(lo(x)))
    const b = rotatedReal(ball(hi(x)))
    assert((hi(a) < 0n && lo(b) > 0n) || (hi(b) < 0n && lo(a) > 0n), 'bracket ' + (j + 1))
    for (const z of [a, b]) assert(abs(z.v) - z.e > units('0.000000000001'))
  }
  console.log('256 disjoint brackets in (13, 480), count 256, gamma_1 < 14.135')
  return gamma
}

module.exports = { certifyZeros }
