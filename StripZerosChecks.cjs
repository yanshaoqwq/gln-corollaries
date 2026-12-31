const assert = require('node:assert/strict')

const PI = Math.PI
const close = (x, y, eps = 2e-11) => assert.ok(Math.abs(x - y) <= eps * (1 + Math.abs(x) + Math.abs(y)), `${x} != ${y}`)
const cadd = (x, y) => ({ re: x.re + y.re, im: x.im + y.im })
const csub = (x, y) => ({ re: x.re - y.re, im: x.im - y.im })
const cmul = (x, y) => ({ re: x.re * y.re - x.im * y.im, im: x.re * y.im + x.im * y.re })
const cscale = (x, t) => ({ re: t * x.re, im: t * x.im })
const cabs = x => Math.hypot(x.re, x.im)
const clog = x => ({ re: Math.log(cabs(x)), im: Math.atan2(x.im, x.re) })
const cdiv = (x, y) => {
  const d = y.re * y.re + y.im * y.im
  return { re: (x.re * y.re + x.im * y.im) / d, im: (x.im * y.re - x.re * y.im) / d }
}
const cpow = (x, n) => {
  let out = { re: 1, im: 0 }
  for (let i = 0; i < n; ++i) out = cmul(out, x)
  return out
}
const catanh = z => cscale(csub(clog(cadd({ re: 1, im: 0 }, z)), clog(csub({ re: 1, im: 0 }, z))), 0.5)
const atanh = x => 0.5 * Math.log((1 + x) / (1 - x))

function parameters(T) {
  const a = T * (1 - T)
  const b = 1 + T
  const c = 0.5
  const q = PI * (b - c) / (4 * a)
  const oneMinusR = 2 / (Math.exp(2 * q) + 1)
  const r = 1 - oneMinusR
  const m = Math.ceil(30 * Math.log(1 / T) / oneMinusR)
  const h = T / (2 * m + 2)
  return { T, a, b, c, q, r, oneMinusR, m, h }
}

// The constants and the two equivalent expressions for 1/(1-r).
for (const T of [0.25, 0.2, 0.1, 0.05, 0.02]) {
  const p = parameters(T)
  assert.ok(p.a > 0 && p.r > 0 && p.r <= 1 && p.oneMinusR > 0)
  assert.ok(p.m * p.oneMinusR >= 30 * Math.log(1 / T) * (1 - 1e-12))
  assert.ok(p.h < T)
  const inverse = 1 / p.oneMinusR
  const inverseClosed = 0.5 * (1 + Math.exp(PI / (4 * T) + 3 * PI / (4 * (1 - T))))
  close(1 / p.oneMinusR, inverse, 2e-8)
  close(inverse, inverseClosed, 2e-10)
  assert.ok(p.m * Math.log1p(-p.oneMinusR) <= 30 * Math.log(T) + 1e-9)
  assert.ok(256 * 72 * T ** 24 < 0.5)
}

// Independent complex evaluation of the disk-to-strip map.
for (const T of [0.25, 0.1, 0.05]) {
  const p = parameters(T)
  const wr = cscale(catanh({ re: p.r, im: 0 }), 4 * p.a / PI)
  close(wr.re, p.b - p.c, 2e-8)
  close(wr.im, 0, 2e-12)
  for (let k = 0; k < 300; ++k) {
    const radius = 0.99 * Math.sqrt((k + 0.5) / 300)
    const angle = 2 * PI * (k * 137.50776405 % 360) / 360
    const z = { re: radius * Math.cos(angle), im: radius * Math.sin(angle) }
    const w = cscale(catanh(z), 4 * p.a / PI)
    assert.ok(Math.abs(w.im) < p.a + 2e-12, `strip failure T=${T}, k=${k}`)
    if (radius <= 0.5) assert.ok(cabs(w) <= 2 * p.a / PI * Math.log(3) + 2e-12)
  }
}

// Exact algebraic taper identity, checked at unrelated complex points.
for (const m of [1, 2, 3, 7, 11]) {
  for (const z of [{ re: 0.17, im: -0.31 }, { re: -0.42, im: 0.08 }, { re: 0.73, im: -0.12 }]) {
    let sum = { re: 0, im: 0 }
    for (let i = 0; i < m; ++i)
      for (let j = 0; j <= m + i; ++j) sum = cadd(sum, cpow(z, j))
    const lhs = cmul(cpow(csub({ re: 1, im: 0 }, z), 2), sum)
    const rhs = csub(cscale(csub({ re: 1, im: 0 }, z), m), cmul(cpow(z, m + 1), csub({ re: 1, im: 0 }, cpow(z, m))))
    close(lhs.re, rhs.re, 2e-10)
    close(lhs.im, rhs.im, 2e-10)
  }
}

// The scalar remainder kernel used in the averaged Taylor polynomial.
for (const m of [1, 2, 5, 13]) {
  for (const u of [0, 0.1, 0.35, 0.8]) {
    let poly = 0
    for (let i = 0; i < m; ++i)
      for (let j = 0; j <= m + i; ++j) poly += u ** j
    const remainder = 1 / (1 - u) - poly / m
    const closed = u ** (m + 1) * (1 - u ** m) / (m * (1 - u) ** 2)
    close(remainder, closed, 2e-11)
  }
}

// On |z| <= 1/2, the real-part estimate gives the T/4 denominator margin.
for (const T of [0.25, 0.1, 0.02]) {
  const p = parameters(T)
  for (let k = 0; k < 250; ++k) {
    const radius = 0.5 * Math.sqrt((k + 0.5) / 250)
    const angle = 2 * PI * (k * 71.123 % 360) / 360
    const z = { re: radius * Math.cos(angle), im: radius * Math.sin(angle) }
    const w = cscale(catanh(z), 4 * p.a / PI)
    const pole = cabs(csub({ re: p.b - 1, im: 0 }, w))
    assert.ok(pole >= T / 4 - 2e-12)
    const beta = 0.999 * ((k * 37 % 251) / 250)
    const gamma = p.h + (T - p.h) * ((k + 0.5) / 250)
    const denominator = cabs(csub(csub({ re: p.b - beta, im: -gamma }, w), { re: 0, im: 0 }))
    assert.ok(denominator >= T / 4 - 2e-12)
  }
}

console.log('StripZerosChecks passed: constants, strip map, taper identity, remainder kernel, and denominator margins')
