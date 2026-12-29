// Reproduce the explicit b = 64 field in ClassTower.md with exact integers.
// No probabilistic primality tests or external packages are needed.
import assert from 'node:assert/strict';

function mod(x, p) {
  const r = x % p;
  return r < 0n ? r + p : r;
}

function power(x, e, p) {
  let value = 1n;
  x = mod(x, p);
  while (e > 0n) {
    if (e & 1n) value = value * x % p;
    e >>= 1n;
    x = x * x % p;
  }
  return value;
}

function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a < 0n ? -a : a;
}

function inverse(a, n) {
  let b = n, x = 1n, y = 0n;
  a = mod(a, n);
  while (b) {
    const q = a / b;
    [a, b] = [b, a - q * b];
    [x, y] = [y, x - q * y];
  }
  assert.equal(a, 1n);
  return mod(x, n);
}

// Used only for the small primes in S, U and for ell.
function prime(n) {
  if (n < 2) return false;
  for (let d = 2; d * d <= n; d++) if (n % d === 0) return false;
  return true;
}

const S = Array.from({ length: 44 }, (_, i) => i).filter(prime).map(BigInt);
assert.equal(S.length, 14);
const U = [59n];
assert(prime(59));
for (let p = 44; U.length < 65; p++) {
  if (p % 24 === 5 && p % 7 === 1 && prime(p)) U.push(BigInt(p));
}
const ell = U.pop();
assert.equal(U.at(-1), 27749n);
assert.equal(ell, 27917n);
const A = U.reduce((a, p) => a * p, 1n);
assert.equal(7n * A % 12n, 1n);

// Every prime divisor of a retained q has multiplicative order of 2
// divisible by A. Thus it exceeds sqrt(q), proving q prime.
const R = [], indices = [];
for (let i = 0n; i <= 40062n; i++) {
  const q = 1n + (4n + 24n * i) * 7n * A;
  assert(q < A * A);
  if (power(2n, q - 1n, q) !== 1n) continue;
  if (!U.every(u => gcd(power(2n, (q - 1n) / u, q) - 1n, q) === 1n)) continue;
  assert.equal(q % 24n, 5n);
  R.push(q);
  indices.push(i);
}
assert.equal(R.length, 256);
assert.equal(indices[0], 89n);
assert.equal(indices.at(-1), 40062n);

function discriminant(x) {
  return 6n ** 6n - 7n ** 7n * x ** 6n;
}

function lift(p) {
  let w;
  if (p % 4n === 3n) {
    w = power(7n, (p + 1n) / 4n, p);
  } else {
    assert.equal(p % 8n, 5n);
    w = power(7n, (p + 3n) / 8n, p);
    if (w * w % p !== 7n) w = w * power(2n, (p - 1n) / 4n, p) % p;
  }
  assert.equal(w * w % p, 7n);
  const y = power(216n * inverse(343n * w, p), (2n * p - 1n) / 3n, p);
  const x = y < p - y ? y : p - y;
  assert.equal(mod(discriminant(x), p), 0n);
  return discriminant(x) % (p * p) === 0n ? x + p : x;
}

let m = 1n, modulus = 6n;
function impose(residue, n) {
  m += modulus * mod((residue - m) * inverse(modulus, n), n);
  modulus *= n;
}

for (const p of S) if (p > 3n) impose(0n, p);
const marked = [...U, ...R, ell];
assert.equal(new Set(marked).size, 321);
for (const p of marked) impose(lift(p), p * p);

assert(m > 0n && m < modulus);
assert.equal(m % 6n, 1n);
for (const p of S) if (p > 3n) assert.equal(m % p, 0n);
for (const p of marked) {
  const r = mod(discriminant(m % (p * p)), p * p);
  assert(r > 0n && r % p === 0n);
}
assert.equal(m.toString().length, 132680);
assert.equal(m % 1000000007n, 713357465n);
assert.equal(m % 1000000009n, 77989880n);
console.log('ClassTower | 256 prime certificates, indices 89 to 40062');
console.log('ClassTower | 14 prescribed primes, 321 valuations equal to one');
console.log('ClassTower | 132680 digits and both residues verified');
