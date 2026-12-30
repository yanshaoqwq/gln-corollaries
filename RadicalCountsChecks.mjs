// Run with node RadicalCountsChecks.mjs next to RadicalCounts.md.
// At degree d, entry i is the coefficient of h^i k^(d-i).
// Keep zero coefficients on both ends, including the direction k = 0.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

const h = [0n, 1n], k = [1n, 0n]
const scale = (n, f) => f.map(c => BigInt(n) * c)
const add = (...forms) => forms.reduce((f, g) => {
  assert.equal(f.length, g.length)
  return f.map((c, i) => c + g[i])
})
const sub = (f, g) => add(f, scale(-1, g))
const mul = (...forms) => forms.reduce((f, g) => {
  const out = Array(f.length + g.length - 1).fill(0n)
  f.forEach((x, i) => g.forEach((y, j) => { out[i+j] += x*y }))
  return out
}, [1n])
const pow = (f, n) => mul(...Array(n).fill(f))
let identities = 0
function same(d, f, g) {
  assert.equal(f.length, d + 1)
  assert.deepEqual(f, g)
  identities++
}
const plus = add(h, k), minus = sub(h, k)
const h2 = pow(h, 2), hk = mul(h, k), k2 = pow(k, 2)
const sq = add(h2, k2)
const quad = (a, b, c) => add(scale(a, h2), scale(b, hk), scale(c, k2))
const disc = ([c, b, a]) => b*b - 4n*a*c

// The two cubics, the quartic, the degree ten identity and the sextics.
same(3, add(mul(h2, add(h, scale(3, k))), mul(k2, add(scale(3, h), k))), pow(plus, 3))
same(3, mul(h2, add(scale(2, h), scale(3, k))),
  add(pow(k, 3), mul(pow(plus, 2), sub(scale(2, h), k))))
const left = add(h, scale(2, k)), right = add(k, scale(2, h))
same(4, mul(pow(h, 3), left), add(mul(pow(k, 3), right), mul(pow(plus, 3), minus)))
const q = [quad(1,3,3), quad(3,3,1), quad(1,-1,1)]
assert.deepEqual(q.map(disc), [-3n,-3n,-3n])
same(10, mul(pow(h, 7), left, q[0]),
  add(mul(pow(k, 7), right, q[1]), mul(pow(plus, 7), minus, q[2])))
const a = [quad(1,1,1), q[2]], b = [quad(1,0,3), q[0], quad(1,-3,3)]
assert.deepEqual([...a,...b].map(disc), [-3n,-3n,-12n,-3n,-3n])
same(6, sub(pow(h, 6), pow(k, 6)), mul(minus, plus, ...a))
same(6, add(pow(h, 6), scale(27, pow(k, 6))), mul(...b))

// Both identities (16) and the four decompositions into differences of squares.
const sum4 = add(pow(h, 4), pow(k, 4)), diff4 = sub(pow(h, 4), pow(k, 4))
const octic = n => add(pow(h, 8), scale(n, pow(hk, 4)), pow(k, 8))
const G = octic(14), J = mul(sum4, octic(-34)), F = mul(hk, diff4)
const U = octic(-14), V = mul(diff4, octic(34)), W = mul(hk, sum4)
same(24, pow(G, 3), add(scale(108, pow(F, 4)), pow(J, 2)))
same(24, pow(V, 2), add(pow(U, 3), scale(108, pow(W, 4))))
const split = (f, g) => mul(sub(f, g), add(f, g))
same(8, G, split(pow(sq, 2), scale(2, mul(hk, sub(h2, k2)))))
same(8, octic(-34), split(sum4, scale(6, pow(hk, 2))))
same(8, U, split(sum4, scale(4, pow(hk, 2))))
same(8, octic(34), split(add(sum4, scale(8, pow(hk, 2))), scale(4, mul(hk, sq))))

// Identity (17) and the two auxiliary differences.
const P = quad(1,2,-1), R = quad(1,-2,-1), S = sq
const end = f => mul(pow(f, 6), sub(scale(4, pow(S, 2)), pow(f, 2)))
const four = mul(hk, sub(k, h), plus)
same(4, add(pow(P, 2), pow(R, 2)), scale(2, pow(S, 2)))
same(4, sub(pow(R, 2), pow(P, 2)), scale(8, four))
same(16, sub(end(R), end(P)), scale(64, mul(pow(S, 6), four)))

// Read the numeric columns of the seven rows from the release manuscript.
const paper = readFileSync(new URL('RadicalCounts.md', import.meta.url), 'utf8')
const section = paper.split('### Seven linear congruences')[1].split('### ')[0]
const rows = section.split(/\r?\n/).filter(line => line.startsWith('| $')).slice(1)
const names = ['P','2S+P','2S-P','S','R','2S+R','2S-R']
const pair = f => [add(scale(2, S), f), sub(scale(2, S), f)]
const forms = [P,...pair(P),S,R,...pair(R)]
const factors = [...forms,h,k,sub(k,h),plus]
assert.deepEqual(forms.map(disc), [8n,-8n,-8n,-4n,8n,-8n,-8n])
const at = (f, x) => f.reduceRight((v, c) => v*x+c, 0n)
const mod = (x, p) => (x%p+p)%p
const primes = new Set()
assert.equal(rows.length, 7)
let lifts = 0
rows.forEach((row, i) => {
  const fields = row.split('|').slice(1, -1).map(x => x.trim().replaceAll('$', ''))
  assert.equal(fields[0], names[i])
  const [p, root, deriv] = fields.slice(2).map(BigInt)
  assert(p > 3n && p <= 43n && !primes.has(p))
  for (let n = 2n; n*n <= p; ++n) assert(p%n !== 0n)
  primes.add(p)
  const f = forms[i]
  assert(root >= 0n && root < p)
  assert.equal(mod(2n*f[2]*root+f[1], p), deriv)
  assert(deriv > 0n)
  factors.forEach((g, j) => assert.equal(at(g, root)%p === 0n, i === j))
  let x = root, power = p
  for (let step = 1; step <= 24; ++step) {
    const hits = []
    for (let v = 0n; v < p; ++v) {
      const y = x + v*power
      if (at(f, y)%(power*p) === 0n) hits.push(y)
    }
    assert.equal(hits.length, 1)
    x = hits[0]
    power *= p
    ++lifts
  }
})

// For the extra line at the endpoint all other values at (0,1) are units.
assert(!primes.has(13n))
for (const f of factors) {
  if (f === h) continue
  assert([1n,-1n,3n].includes(at(f, 0n)))
  assert(at(f, 0n)%13n !== 0n)
}
console.log({ identities, roots: primes.size, lifts, extraLine: 'passed' })

// Optional finite checks. The proofs of the gcd and the signs are in §§7 and 4.
if (process.argv.includes('--samples')) {
  const gcd = (a, b) => b === 0n ? a : gcd(b, a%b)
  let pairs = 0, cases = 0
  for (let x = 1n; x <= 401n; x += 2n) {
    for (let y = 1n; y <= 401n; y += 2n) {
      if (gcd(x,y) !== 1n) continue
      const p = x*x+2n*x*y-y*y, r = x*x-2n*x*y-y*y, s = x*x+y*y
      const first = p**6n*(4n*s*s-p*p), last = r**6n*(4n*s*s-r*r)
      assert.equal(first+64n*s**6n*x*y*(y-x)*(x+y), last)
      assert.equal(gcd(first,last), 768n)
      pairs++
    }
  }

  function binomial(n, k) {
    return k === 0 ? 1n : BigInt(n)*binomial(n-1,k-1)/BigInt(k)
  }
  function block(u, v) {
    const memo = new Map()
    return function phi(b, i, j) {
      const key = [b,i,j].join(',')
      if (!memo.has(key)) {
        let value = 0n
        if (j && !i) value = binomial(b+j-1,b)*u**BigInt(b)*(u+v)**BigInt(j-1)
        if (j && i) value = u*phi(b,i-1,j)+v*phi(b,i,j-1)
        memo.set(key, value)
      }
      return memo.get(key)
    }
  }
  for (let u = 1n; u <= 5n; u++) for (let v = 1n; v <= 5n; v++) {
    const f = block(u,v), g = block(v,u), w = u+v
    const row = (b,i,j) => [f(b,i,j), (-1n)**BigInt(b)*g(b,j,i)]
    for (let A = 1; A <= 10; A++) for (let B = 1; B <= 10; B++) {
      for (let l = 1; l <= 10; l++) {
        const one = row(l-1,B+1,A+1), two = row(l,B,A+1)
        assert(one[0] > 0n && two[0] > 0n && one[1]*two[1] < 0n)
        assert(one[0]*two[1] !== two[0]*one[1])
        const H = 2n*(2n*w)**BigInt(A+B+l)
        for (const [x,y] of [one,two]) {
          for (const [value,base,e] of [[x,u,B+l],[y,v,A+l],[x+y,w,A+B]]) {
            assert.equal(value%base**BigInt(e), 0n)
            assert(value <= H && -value <= H)
          }
        }
        cases++
      }
    }
  }
  console.log({ oddCoprimePairs: pairs, balancedCases: cases })
}
