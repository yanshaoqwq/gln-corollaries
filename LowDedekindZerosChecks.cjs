'use strict'
// Run with Node, from any directory. These are floating-point diagnostics.
const assert = require('node:assert/strict')
const { PI: pi, abs, sin, cos, log, exp, sqrt, atan } = Math

function H (x) {
  const a = abs(x), t = pi / 2 * (a - 1)
  return ((pi / 2) * (t === 0 ? 1 : sin(t) / t) / (1 + a)) ** 2
}
function P (x) {
  const X = x * x
  if (X === 9) return 0
  return -H(x) * (X - 1) / (X - 9)
}
const U = x => H(x) + P(x)
const J = v => abs(v) < 1 ? sin(pi * abs(v)) ** 3 : 0
function K (v) {
  if (abs(v) >= 1) return 0
  const w = pi * (1 - abs(v))
  return pi / 4 * (sin(w) - w * cos(w))
}
const L = v => K(v) - pi / 12 * J(v)
const F = (x, a, y, e) => a / 2 * (U(a * (x - y)) + U(a * (x + y))) - (1 - e) * H(x)
const transform = (v, a, y, e) => L(v / a) * cos(pi * y * v) - (1 - e) * K(v)

function simpson (fn, end, n) {
  const h = end / n
  let sum = fn(0) + fn(end)
  for (let i = 1; i < n; ++i) sum += (i % 2 ? 4 : 2) * fn(i * h)
  return h * sum / 3
}
function compareTransform (fn, ft) {
  let error = 0
  for (const v of [0, 0.04, 0.2, 0.5, 0.75, 0.93, 1, 1.01, 1.2, 1.7, 2.1]) {
    const t = 2 * simpson(x => fn(x) * cos(pi * v * x), 256, 65536)
    error = Math.max(error, abs(t - ft(v)))
  }
  assert(error < 2e-7, 'Fourier residual ' + error)
  return error
}

// The exact-ratio tests. The second shift pair covers each other's zeros.
function modulation (lambda, xi, eta) {
  const modes = [[1, 0]]
  for (const k of [1, 2, 3]) {
    modes.push([(k === 2 ? -2 : 1) * (k * k + lambda ** 2) ** 1.5 / 128,
      atan(lambda / k) / pi])
  }
  if (eta) {
    modes.push([-eta, 0.5], [4096 * eta, 1 + xi], [4096 * eta, 1 + 2 * xi])
  }
  return [
    x => P(x) * modes.reduce((s, [a, u]) => s + a * cos(pi * u * x), 0),
    v => -pi / 24 * modes.reduce((s, [a, u]) => s + a * (J(v - u) + J(v + u)), 0)
  ]
}

const errors = [compareTransform(H, K), compareTransform(U, L),
  compareTransform(x => F(x, 0.8, 6.5, 0.0001), v => transform(v, 0.8, 6.5, 0.0001)),
  compareTransform(...modulation(0.5, 0.1, 1e-6))]
console.log('Maximum Fourier residual', Math.max(...errors))
for (let i = 0; i <= 10000; i++) {
  const v = i / 10000
  assert(L(v) >= -1e-14 && L(v) <= K(v) + 1e-14)
}
for (const R of [8, 32, 128]) {
  for (const a of [0.35, 0.8, 0.99, 0.9999]) {
    const b = 3 / a
    const e = 0.01 * (1 - a) ** 2 / (R * R)
    for (const y of [0, b, 11, 130]) {
      for (let i = 0; i <= 20000; ++i) {
        const z = i / 20000
        const v = log(2) / R + (1 - log(2) / R) * z
        assert(transform(v, a, y, e) <= 1e-13)
        assert(F(y + b + 60 * z, a, y, e) <= 1e-13)
        assert(F((y === 0 ? 1 : y - b) * z, a, y, e) <= 1e-13)
      }
      assert(F(0, a, y, e) <= -0.1)
    }
  }
  for (const lambda of [0.05, 0.5, 1]) {
    for (const eta of [0, 1e-6 * lambda / R ** 2]) {
      const [fn, ft] = modulation(lambda, 0.1, eta)
      assert(abs(ft(0) - pi * eta / 12) < 1e-14)
      for (let i = 0; i <= 40000; i++) {
        const z = i / 40000
        const v = log(2) / R + (2.3 - log(2) / R) * z
        assert(ft(v) <= 1e-14)
        assert(fn(z) <= 1e-14 && fn(3 + 40 * z) <= 1e-14)
      }
    }
  }
}
console.log('Spatial and frequency sign samples passed.')

// Independent comparison of the two sides of the explicit formula.
// For Q(i), add roots of the Dirichlet beta function to the zeta data.
// Find sign changes of the real completed beta function by rotation.
// Use Stirling at 20.75 + it/2 and Euler acceleration of the alternating tail.
function betaReal (t) {
  const y = t / 2, x = 20.75, d = x * x + y * y
  let phase = y * log(4 / pi) + (x - 0.5) * atan(y / x) + y * (log(d) / 2 - 1)
    - y / (12 * d) + (3 * x * x * y - y ** 3) / (360 * d ** 3)
  for (let j = 0; j < 20; j++) phase -= atan(y / (0.75 + j))
  function term (j) {
    const n = 2 * j + 1
    return cos(phase - t * log(n)) / sqrt(n)
  }
  let sum = 0
  for (let j = 0; j < 128; j += 2) sum += term(j) - term(j + 1)
  const a = Array.from({ length: 36 }, (_, j) => term(j + 128))
  while (a.length) {
    sum += a[0] / 2
    for (let k = 1; k < a.length; k++) a[k - 1] = (a[k - 1] - a[k]) / 2
    a.pop()
  }
  return sum
}
function betaRoots () {
  const zeros = []
  let prev = betaReal(0)
  for (let j = 1; j <= 16000; ++j) {
    let lo = (j - 1) / 80, hi = j / 80
    const value = betaReal(hi)
    if (prev * value < 0) {
      for (let k = 0; k < 42; k++) {
        const u = (lo + hi) / 2
        if (prev * betaReal(u) > 0) lo = u
        else hi = u
      }
      zeros.push((lo + hi) / 2)
    }
    prev = value
  }
  assert(abs(zeros[0] - 6.0209489046976) < 1e-10)
  return zeros
}
const riemann = require('./PsiCertificate/ordinates.json').map(x => x / 1e10)
const beta = betaRoots()

// Evaluate U(z) by complex arithmetic for the two shifted pole evaluations.
const mul = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c]
const inv = ([x, y]) => [x / (x * x + y * y), -y / (x * x + y * y)]
function realU (x, y) {
  const [r, i] = mul([x, y], [x, y])
  const c = [cos(pi * x / 2) * Math.cosh(pi * y / 2), -sin(pi * x / 2) * Math.sinh(pi * y / 2)]
  const a = mul(c, inv([1 - r, -i]))
  return 8 * mul(mul(a, a), inv([9 - r, -i]))[0]
}
function compareFormula (gaussian, R, y) {
  const a = 0.75, eta = 0.0005
  const f = t => F(R * t / pi, a, y, eta)
  const ft = u => pi / R * transform(u / R, a, y, eta)
  const lhs = 4 * pi * (gaussian ? riemann.concat(beta) : riemann)
    .reduce((s, t) => s + f(t), 0)
  const h = R / (2 * pi)
  const pole = a * realU(a * y, a * h) - (1 - eta) * (Math.cosh(R / 4) / (1 + h * h)) ** 2
  const mass = ft(0)
  let rhs = 4 * pi * pole + (gaussian ? log(4) * mass : 0)
  for (const mu of (gaussian ? [0, 1] : [0])) {
    const psi = -0.5772156649015329 - 3 * log(2) + (mu - 0.5) * pi
    rhs += (psi - log(pi)) * mass
    const integral = u => u === 0 ? 0 :
      2 * exp(-(0.5 + mu) * u) / (-Math.expm1(-2 * u)) * (mass - ft(u))
    rhs += simpson(integral, 80, 160000)
  }
  const composite = new Uint8Array(Math.floor(exp(R)) + 1)
  for (let p = 2; p < composite.length; p++) {
    if (composite[p]) continue
    for (let j = p * p; j < composite.length; j += p) composite[j] = 1
    for (let m = p; m < composite.length; m *= p) {
      const chi = m % 2 === 0 ? 0 : (m % 4 === 1 ? 1 : -1)
      rhs -= 2 * log(p) * (gaussian ? 1 + chi : 1) * ft(log(m)) / sqrt(m)
    }
  }
  const error = abs(lhs - rhs)
  console.log(gaussian ? 'Q(i)' : 'Q', { R, y, lhs, rhs, error })
  assert(error < 5e-8)
}
for (const gaussian of [false, true]) {
  compareFormula(gaussian, 8, 0)
  compareFormula(gaussian, 10, 6.0209489046976 * 10 / pi)
  compareFormula(gaussian, 12, 14.1347251417 * 12 / pi)
}
