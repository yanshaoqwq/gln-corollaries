'use strict'

// Run with node verify-increments.cjs. All numerical quantities are BigInts.
const assert = require('node:assert/strict')

function factorial(n) {
  let f = 1n
  for (let k = 2n; k <= n; k++) f *= k
  return f
}

function exact(a, b) {
  assert(b > 0n && a % b === 0n)
  return a / b
}

function ceiling(a, b) {
  assert(b > 0n)
  const q = a > 0n ? (a + b - 1n) / b : a / b
  assert(q * b >= a && (q - 1n) * b < a)
  return q
}

// Return the numerator of the sixth Taylor polynomial for exp(p/q)
// on denominator q^6 6!.
function exp6(p, q) {
  let sum = 0n
  for (let j = 0n; j <= 6n; j++) {
    sum += p ** j * q ** (6n - j) * exact(factorial(6n), factorial(j))
  }
  return sum
}

function checkEnds() {
  // At r = 1/s compare r + r^2/4 with 1 - r^2/4.
  const s = 2n
  assert(4n * s + 1n < 4n * s ** 2n - 1n)
  // The positive corrections after division by r^2 increase with r.
  const a = 64n * s ** 2n       // r^2/64 = 1/a
  const b = 3n * (8n * s - 1n)  // r/(24(1-r/8)) = 1/b
  assert(50n * (a * b - 4n * (a + b)) > 11n * 4n * a * b)

  // e <= P_6(1) + 8/(7 * 7!) < 68/25. Use denominator 7 * 7!.
  assert(25n * (49n * exp6(1n, 1n) + 8n) < 68n * 7n * factorial(7n))
  // sqrt(4/3 + 1/16) < 119/100, and the two tails cost < 1/25.
  assert((4n * 16n + 3n) * 100n ** 2n < 3n * 16n * 119n ** 2n)
  assert(25n * 2n * 17n ** 32n * 25n < 8n * 25n ** 32n)
  // exp(79/50) > 24/5.
  assert(5n * exp6(79n, 50n) > 24n * 50n ** 6n * factorial(6n))
}

const d = 128n
const base = 4n * d
const cutoff = 40n
const Q = base ** (3n * cutoff) * factorial(cutoff) * factorial(2n * cutoff)

function checkErrors() {
  // For r <= 16 the two tails in order start at 41.
  assert(10n ** 10n * 2n * 8n ** 41n * 42n < factorial(41n) * (42n - 8n))
  // For each order the series tail starts at j = 41.
  // Use 8^k/k! <= 8^8/8! and a subsequent ratio <= 64/42^2.
  const bound = 8n ** 90n * 42n ** 2n
  const denom = factorial(8n) * factorial(41n) ** 2n * (42n ** 2n - 64n)
  assert(10n ** 20n * bound < denom)
  const slots = 1n + (2n * cutoff) / 3n
  assert(slots === 27n)
  assert(slots + 10n ** 10n < 10n ** 12n) // in units of 10^(-20)
  // sqrt(slots/2)/(2d) < 1/64.
  assert(slots * 64n ** 2n < 8n * d ** 2n)
}

// At the midpoint r/2 = p/base. Store exact coefficients for each
// Q-scaled polynomial after pulling out p^k. Horner uses -p^2.
function coefficients() {
  const rows = new Map()
  for (let k = 0n; k <= cutoff; k++) {
    const row = []
    for (let j = cutoff; j >= 0n; j--) {
      const den = base ** (k + 2n * j) * factorial(j) * factorial(k + j)
      row.push(exact(Q, den))
    }
    rows.set(k, row)
  }
  return rows
}

function midpointMaximum(rows, p) {
  const square = p * p
  const weights = new Map()
  for (const [k, row] of rows) {
    let y = 0n
    for (const c of row) y = c - square * y
    weights.set(k, p ** k * (y < 0n ? -y : y))
  }

  // Before processing k these are the optima through k-3, k-2, k-1.
  let back = 0n, middle = 0n, last = 0n
  for (let k = -cutoff; k <= cutoff; k++) {
    const take = back + weights.get(k < 0n ? -k : k)
    back = middle
    middle = last
    if (take > last) last = take
  }
  return last
}

function checkIntegral() {
  const rows = coefficients()
  const allowance = exact(Q, 64n) + exact(Q, 10n ** 8n)
  let upper = 0n, cells = 0n
  for (let i = d / 2n; i < 16n * d; i++) {
    const opt = midpointMaximum(rows, 2n * i + 1n)
    // log B <= B - 1. Integrate the constant upper bound against dr/r^2.
    upper += ceiling(d * (opt + allowance - Q), i * (i + 1n))
    cells++
  }
  assert(cells === 1984n)
  assert(25n * upper < -Q)
  const scaled = ceiling(1000000n * upper, Q)
  assert(scaled <= -49155n)
  // End contributions <= -11/100 and < 13/100.
  assert(100n * upper + (13n - 11n) * Q < -2n * Q)
  console.log('Cells', cells.toString())
  console.log('Middle integral upper bound', scaled.toString() + '/1000000')
  console.log('Full resonance integral < -1/50')
}

checkEnds()
checkErrors()
checkIntegral()
