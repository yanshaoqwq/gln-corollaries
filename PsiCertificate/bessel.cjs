// Endpoint tests for the envelope |J_k(x)| <= min(1, 0.8 x^(-1/3)).
'use strict'

const assert = require('node:assert/strict')
const { abs, root } = require('./intervals.cjs')

const M = 10n ** 720n
const error = M / 10n ** 60n

function checkEstimates() {
  // At order zero maximize x^(1/3) (1 - 15 x^2/64) on [0,1].
  assert(64n * 6n ** 6n * 5n ** 6n < 105n * 7n ** 6n * 4n ** 6n)
  // Q_n(x0) (x0-n)^2/2 <= (4/5)^3 + (4/5)^2/18 for n >= 1.
  assert(64 * 18 + 16 * 5 < 125 * 18)

  // Any consecutive product of ratios is bounded by exp(1210).
  // There are at most 5200 divisions, and each loses less than one unit.
  assert(272n ** 1210n < 100n ** 1210n * 10n ** 526n)
  const perTerm = 5200n * 10n ** 526n

  // At a computed zero past index 1200, even the exact term is <= perTerm.
  // Each later ratio is < 26/100. Sum (10000 + 2h) (26/100)^h, h >= 1.
  assert(100 * 1210 * 1210 < 26 * 4 * 1201 * 1201)
  assert(10000 * 26 * 74 + 2 * 26 * 100 < 4000 * 74 * 74)
  assert(1200 + 2 * 4000 < 10000)
  assert((4001n * 10000n + 4000n) * perTerm < error)
}

// x = X/100. Accumulate J_n(x) and x J_n'(x) in units of 1/M.
function pair(n, X) {
  let term = M
  for (let j = 1n; j <= n; j++) term = term * X / (200n * j)
  let value = term, derivative = n * term
  const square = X * X
  for (let j = 1n; j <= 4000n; j++) {
    term = term * square / (40000n * j * (n + j))
    const signed = j % 2n === 1n ? -term : term
    value += signed
    derivative += (n + 2n * j) * signed
    if (term === 0n && j > 1200n) return [value, derivative]
  }
  throw new Error('Bessel truncation failed at order ' + n)
}

function certifyEnvelope() {
  checkEstimates()
  for (let n = 0n; n <= 1200n; n++) {
    const X = n === 0n ? 100n : 100n * n + 8n * root(1000n * n, 3)
    assert(X > 0n && X <= 121000n)
    const [s, t] = pair(n, X)
    const w = 3n * t + s
    if (n > 0n) assert(w > 4n * error, 'endpoint derivative at order ' + n)

    // Energy = x^(2/3) (J_n^2 + (3x J_n' + J_n)^2/(9x^2 - 9n^2 + 1)).
    // Cube the comparison of positive quantities to avoid fractional powers.
    const H = 9n * X * X - 10000n * (9n * n * n - 1n)
    assert(H > 0n)
    const a = abs(s) + error, b = abs(w) + 4n * error
    const num = H * a * a + 10000n * b * b
    const den = H * M * M
    assert(X * X * (1000n * num) ** 3n < 10000n * (617n * den) ** 3n,
      'energy at order ' + n)
  }
  assert(617 * 25 < 16 * 1000)
  console.log('1201 Bessel orders, endpoint energies < 0.617')
}

module.exports = { certifyEnvelope }
