// Run node PsiCertificate/verify.cjs from the repository root.
'use strict'

const assert = require('node:assert/strict')
const {
  D, ball, units, lo, hi, mag, I, zero, one, two, add, neg, sub, widen,
  scale, times, by, q, mul, sq, div, root, sqrt, pi, cos, exp
} = require('./intervals.cjs')
const { certifyZeros } = require('./zeros.cjs')
const { certifyEnvelope } = require('./bessel.cjs')
const { certifyPacking } = require('./packing.cjs')
const { b, h, d, normal, checkTail, checkResonances, certifyConclusion } = require('./guards.cjs')

function report(name, x, lower, upper) {
  assert(lo(x) > units(lower) && hi(x) < units(upper), name + ' outside claimed bounds')
  console.log(lower + ' < ' + name + ' < ' + upper)
}

function parameters(gamma) {
  const weights = gamma.map(t =>
    div(times(exp(neg(sq(mul(b, t)))), 2), add(q(1, 4), sq(t))))
  const head = weights.slice(0, 100)
  const variance = head.reduce(add, zero)
  const tail = weights.slice(100).reduce(add, zero)
  const rms = div(add(sqrt(tail), checkTail()), sqrt(variance))
  const amplitudes = head.map(w => div(times(w, 2), variance))
  const cosines = gamma.slice(0, 100).map(t => cos(mul(h, t)))
  for (let j = 0; j < 100; j++) {
    assert(lo(amplitudes[j]) > 0n && hi(sqrt(amplitudes[j])) < units('0.85'))
    assert(mag(cosines[j]) < D)
  }
  report('variance', variance, '0.027390834205', '0.027390834207')
  report('RMS ceiling', rms, '0.000795787164', '0.000795787165')
  return { amplitudes, cosines, rms }
}

// Bound s^2 a_j^2 (1 + u^2 + 2uc) on one rectangle.
// For the minimum project -c onto [x,y]. The maximum is at an endpoint.
function argumentBounds(L, U, x, y, a2, c) {
  const p = ball(lo(c)), r = ball(hi(c))
  const u = -p.v < x.v ? x : (-p.v > y.v ? y : neg(p))
  const f = (z, w) => add(one, mul(z, add(z, times(w, 2))))
  const lower = lo(mul(sq(L), mul(a2, f(u, p))))
  const factor = mul(sq(U), a2)
  const left = hi(mul(factor, f(x, r))), right = hi(mul(factor, f(y, r)))
  const upper = left > right ? left : right
  assert(0n < lower && lower <= upper && upper < 1200n ** 2n * D)
  return [lower, upper]
}

// Sum of block maxima in millionths. Lower and upper bound the squared
// argument in units of 1/D. The last 20 millionths pay for both tails.
const million = 1000000n
function blockWeight(lower, upper) {
  const next = root(800000n ** 6n * D / lower, 6) + 1n
  const envelope = next < million ? next : million
  let blocks = 1n
  for (let k = 41n; k * k * D < 4n * upper; k += 81n) blocks += 2n
  return blocks * envelope + 20n
}

function cover({ amplitudes, cosines }) {
  checkResonances()
  let worst = 0n, count = 0
  let L = I(12)
  while (L.v < 650n * D) {
    // Compare before dividing. 4^17 divides 12D, but 4^18 does not.
    const U = 5n * L.v >= 4n * 650n * D ? I(650) : scale(L, 5, 4)
    assert(L.e === 0n && U.e === 0n && L.v < U.v)
    for (const sign of [1, -1]) {
      for (let i = 0; i < 32; i++) {
        const x = q(i, 32), y = q(i + 1, 32)
        assert(x.e === 0n && y.e === 0n)
        let product = 1n
        for (let j = 0; j < 100; j++) {
          const c = times(cosines[j], sign)
          const [lower, upper] = argumentBounds(L, U, x, y, amplitudes[j], c)
          product *= blockWeight(lower, upper)
        }
        const bound = hi(q(product, million ** 100n))
        if (bound > worst) worst = bound
        count++
      }
    }
    L = U
  }
  assert.equal(L.v, 650n * D)
  assert.equal(count, 1152)
  assert(worst < units('0.000007234613'))
  console.log('1152 cells, largest upper product < 0.000007234613')
  return worst
}

// Simultaneous three-term recurrences for P_8 and its derivative.
function legendre(x) {
  let p = one, previous = zero, dp = zero, previousD = zero
  for (let j = 1; j <= 8; j++) {
    const next = by(sub(times(mul(x, p), 2 * j - 1), times(previous, j - 1)), j)
    const slope = times(add(p, mul(x, dp)), 2 * j - 1)
    const nextD = by(sub(slope, times(previousD, j - 1)), j)
    previous = p
    p = next
    previousD = dp
    dp = nextD
  }
  return [p, dp]
}

function nodes() {
  const grid = []
  let last = 0n
  for (const m of [183434642495649804939476142360n, 525532409916328985817739049189n,
                   796666477413626739591553936476n, 960289856497536231683560868569n]) {
    const x = ball(m * 100n, 10n ** 7n)
    assert(last < lo(x) && hi(x) < D)
    last = hi(x)
    const l = legendre(ball(lo(x)))[0], r = legendre(ball(hi(x)))[0]
    assert((hi(l) < 0n && lo(r) > 0n) || (hi(r) < 0n && lo(l) > 0n))
    const w = div(two, mul(sub(one, sq(x)), sq(legendre(x)[1])))
    const weight = scale(w, 3, 4)
    assert(lo(weight) > 0n)
    for (let j = 0; j < 8; j++) {
      for (const sign of [-1, 1]) {
        const t = scale(add(I(2 * j + 1), times(x, sign)), 3, 4)
        assert(lo(t) > 0n && hi(t) < 12n * D)
        const gaussian = exp(neg(by(sq(mul(t, d)), 2)))
        grid.push({ t, weight, gaussian })
      }
    }
  }
  assert.equal(grid.length, 64)
  const mass = grid.map(x => x.weight).reduce(add, zero)
  assert(lo(mass) <= 12n * D && hi(mass) >= 12n * D)
  return grid
}

// J_0(2 sqrt(z)). Evaluate the alternating series at the midpoint.
// scale accounts for both the previous radius and the new residual.
function nextTerm(term, midpoint, j) {
  return scale(term, -midpoint, D * j * j)
}

function J(z) {
  assert(lo(z) >= 0n && hi(z) < 110n * D)
  let term = one, sum = one
  for (let j = 1n; j <= 90n; j++) {
    term = nextTerm(term, z.v, j)
    sum = add(sum, term)
    if (D * j * j > z.v && mag(term) < 10n ** 9n) {
      assert(sum.e < 90n * 10n ** 12n)
      // All later ratios are below one. Pay the last magnitude for
      // the remainder and z.e for the Lipschitz shift of the argument.
      return widen(sum, z.e + mag(term))
    }
  }
  throw new Error('J_0 series did not converge')
}

function quadrature({ amplitudes, cosines }) {
  function phi(s, t) {
    const u = by(add(sq(s), sq(t)), 4), w = by(mul(s, t), 2)
    let product = one
    for (let j = 0; j < 100; j++) {
      const z = mul(amplitudes[j], add(u, mul(w, cosines[j])))
      product = mul(product, J(z))
    }
    return product
  }

  const grid = nodes()
  let P = zero, Q = zero
  for (const [i, x] of grid.entries()) {
    const s = x.t, a = mul(x.weight, x.gaussian)
    Q = add(Q, mul(a, phi(s, zero)))
    // Symmetry applies to the independent product in this rule.
    for (let j = 0; j <= i; j++) {
      const y = grid[j], t = y.t
      const diff = sub(phi(s, neg(t)), phi(s, t))
      const weight = mul(a, mul(y.weight, y.gaussian))
      const term = mul(weight, div(diff, mul(s, t)))
      P = add(P, times(term, i === j ? 1 : 2))
    }
  }
  P = sub(q(1, 2), div(P, sq(pi)))
  Q = mul(normal, Q)
  report('P*', P, '0.21707379507', '0.21707379519')
  report('Q*', Q, '0.009600650331', '0.009600650333')
  return { P, Q }
}

function verify() {
  const gamma = certifyZeros()
  const data = parameters(gamma)
  certifyEnvelope()
  const worst = cover(data)
  const { P, Q } = quadrature(data)
  certifyConclusion(P, Q, data.rms, worst, gamma[0])
  certifyPacking()
  console.log('Finite checks passed. Analytic hypotheses and independence are external.')
}

if (require.main === module) verify()
module.exports = { nodes, nextTerm, J }
