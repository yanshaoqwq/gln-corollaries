// Regression witnesses and small independent checks. Run with Node.js.
'use strict'

const assert = require('node:assert/strict')
const { D, abs, ball, units, lo, hi, I, scale, by, q, mul, div,
  add, zero, one, root, sqrt, factorial } = require('./intervals.cjs')
const { nodes, nextTerm, J } = require('./verify.cjs')
const { certifyZeros } = require('./zeros.cjs')
const { separatedMaximum } = require('./packing.cjs')

// Test whether an interval in units contains the rational number n/d in units.
function contains(x, n, d) {
  assert(d !== 0n)
  assert(abs(n - x.v * d) <= x.e * abs(d))
}

function regressions() {
  // Original atan(1/5), Horner step 87.
  const x = ball(1123595505617977528089887640449n, 2n)
  const y = ball(-4000000000000000000000000000000n, 1n)
  const C = abs(x.v) * y.e + abs(y.v) * x.e + x.e * y.e
  const oldProduct = ball(x.v * y.v / D, C / D + 1n)
  const point = hi(x) * lo(y)
  assert.equal(lo(oldProduct) * D - point, 5123595505617977528089887640451n)
  contains(mul(x, y), point, D)

  // Original cos(480 log 2), first Taylor division.
  const t = ball(-8890809908888477466065561246243n, 6084n)
  const oldQuotient = ball(t.v / 2450n, t.e / 2450n + 1n)
  assert.equal(lo(oldQuotient) * 2450n - lo(t), 1027n)
  contains(by(t, 2450), lo(t), 2450n)

  // Original Q rule, last panel, first factor, positive small node.
  // At step 6 the old radius failed even as a map of the input interval.
  const z = 2288103730785282005272732343963828n
  const previous = ball(-43552797305084804184526765144610796n, 22n)
  const k = 36n * D
  const rad = previous.e * z / k + 1n
  const loss = abs((-previous.v * z) % k) + previous.e * z - rad * k
  assert.equal(loss, 1752982703755394595212086529491304n)
  for (const u of [lo(previous), hi(previous)]) contains(nextTerm(previous, z, 6n), -z * u, k)

  // Stronger failure. At grid[4] the actual fourth term for the original
  // midpoint falls outside its computed ball. Reconstruct it as a fraction.
  const Z = 230255798608842572465155293398552n
  let old = one, repaired = one, n = D, d = 1n
  for (let j = 1n; j <= 4n; j++) {
    const den = D * j * j
    old = ball(-old.v * Z / den, old.e * Z / den + 1n)
    assert(!(den > Z && abs(old.v) + old.e < 10n ** 9n))
    repaired = nextTerm(repaired, Z, j)
    n *= -Z
    d *= den
    contains(repaired, n, d)
  }
  assert.equal(old.e, 1n)
  const difference = abs(n - old.v * d)
  assert(10857n * d < 10000n * difference && 10000n * difference < 10858n * d)
  console.log('Reproduced all four rounding failures and enclosed the missed values')
}

function arithmetic() {
  const samples = []
  for (const v of [-D - 7n, -D / 3n, -2n, 0n, 3n, D / 7n, D + 1n]) {
    for (const e of [0n, 1n, 3n, D / 11n]) samples.push(ball(v, e))
  }
  for (const x of samples) {
    for (const a of [lo(x), hi(x)]) {
      for (const k of [-2450n, -3n, 1n, 2n, 7n, D + 1n]) {
        contains(by(x, k), a, k)
        contains(scale(x, -11, k), -11n * a, k)
      }
      for (const y of samples) {
        for (const b of [lo(y), hi(y)]) {
          contains(mul(x, y), a * b, D)
          if (abs(y.v) > y.e) contains(div(x, y), D * a, b)
        }
      }
    }
  }
  for (const n of [0n, 1n, 2n, 9n, D - 1n, D + 1n]) {
    for (const k of [2n, 3n, 6n]) {
      assert.equal(root(n ** k, k), n)
      assert.equal(root((n + 1n) ** k - 1n, k), n)
    }
  }
  assert.equal(units('-0.1'), -D / 10n)
  assert.throws(() => units('1e-8'))
  assert.throws(() => units('0.' + '1'.repeat(33)))
  assert.throws(() => I(Number.MAX_SAFE_INTEGER + 1))
  assert.throws(() => by(one, 0))
  assert.throws(() => div(one, ball(-1n, 1n)))
  assert.throws(() => sqrt(ball(1n, 2n)))
  assert.throws(() => ball(0n, -1n))
  assert.throws(() => J(I(110)))
  assert.throws(() => J(ball(0n, 1n)))
}

// Use a single common denominator to evaluate two consecutive exact
// partial sums. The alternating tail places the value between them.
function series() {
  for (const [p, r] of [[0n, 1n], [1n, 4n], [4n, 1n], [24n, 1n], [109n, 1n]]) {
    const result = J(q(p, r))
    const den = r ** 81n * factorial(81) ** 2n
    let sum = 0n
    for (let j = 0; j <= 81; j++) {
      const divisor = r ** BigInt(j) * factorial(j) ** 2n
      assert.equal(den % divisor, 0n)
      sum += (-p) ** BigInt(j) * (den / divisor)
      if (j >= 80) contains(result, D * sum, den)
    }
  }
}

function moments() {
  const grid = nodes()
  let powers = grid.map(() => one)
  for (let k = 0; k <= 15; k++) {
    const sum = grid.map((x, i) => mul(x.weight, powers[i])).reduce(add, zero)
    contains(sum, D * 12n ** BigInt(k + 1), BigInt(k + 1))
    powers = grid.map((x, i) => mul(x.t, powers[i]))
  }
}

function packing() {
  const weights = [3n, 7n, 1n, 2n, 4n, 2n, 1n, 7n, 3n]
  let best = 0n
  for (let mask = 0; mask < (1 << weights.length); mask++) {
    if (mask & ((mask << 1) | (mask << 2))) continue
    const sum = weights.reduce((s, w, i) => s + (mask & (1 << i) ? w : 0n), 0n)
    if (sum > best) best = sum
  }
  assert.equal(separatedMaximum(weights), best)
}

// The running verifier propagates radii term by term. Also check
// the coarser estimates for the quadrature and separate integral series.
function seriesBudgets() {
  assert(4 * 110 < 21 * 21)
  assert(272n ** 21n < 2n * 10n ** 9n * 100n ** 21n)
  assert(91n * 90n * 2n * 10n ** 9n < 90n * 10n ** 12n)
  assert(272n ** 16n < 10n ** 7n * 100n ** 16n)
  const perTerm = 120n * 10n ** 7n
  const allowance = D / 10n ** 15n
  // At a rounded zero the omitted alternating tail costs at most
  // one more per-term bound. After index 80 use a factorial estimate.
  assert(82n * perTerm < allowance)
  const spare = allowance - 81n * perTerm
  assert(272n ** 8n * 8n ** 162n * D < spare * 100n ** 8n * factorial(81) ** 2n)
}

function badSeeds() {
  const source = require('./ordinates.json')
  const text = require('node:fs').readFileSync(require.resolve('./ordinates.json'), 'utf8')
  assert(/^\s*\[\s*\d+(?:\s*,\s*\d+)*\s*\]\s*$/.test(text))
  assert.deepEqual(source.map(BigInt), text.match(/\d+/g).map(BigInt))
  assert.throws(() => certifyZeros(source.slice(1)))
  const copy = source.slice()
  copy[0] = source[1]
  assert.throws(() => certifyZeros(copy), /bracket order/)
  copy[0] = source[0] + 1000000
  assert.throws(() => certifyZeros(copy), /bracket 1$/)
}

regressions()
arithmetic()
series()
moments()
packing()
seriesBudgets()
badSeeds()
console.log('Endpoint, series, polynomial, packing and bad-input tests passed')
