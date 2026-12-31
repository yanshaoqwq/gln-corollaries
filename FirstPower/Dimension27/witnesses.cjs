// Exact check of the group-specific examples using just integer linear algebra.
// Run with node witnesses.cjs. No packages or input files are needed.
'use strict';
const assert = require('node:assert/strict');

const examples = [
  // name, group, bits in y,x,z order, angle rank, #support 18, #support 24
  ['cyclic', 'C', '111000000 000000000 000000000', 25, 6, 0],
  ['C9 x C3', 'D', '100000000 000010000 000010000', 25, 6, 0],
  ['C3 cubed', 'E', '110000000 101000000 000100001', 25, 6, 0],
  ['rank 25 H0', 0, '110000000 100000001 000010010', 25, 6, 0],
  ['rank 25 H1', 1, '100100000 000000110 000100100', 25, 6, 0],
  ['rank 19 H0', 0, '111000000 011100000 100001010', 19, 6, 0],
  ['rank 19 H1', 1, '111000000 011100000 100001010', 19, 6, 0],
  ['rank 21 H1', 1, '000000000 101100000 110010000', 21, 18, 0],
  ['pure rank 19 H1', 1, '110100000 000001101 011110110', 19, 24, 0],
  ['second rank 19', 1, '010100000 001100000 000010010', 19, 6, 18],
  ['rank 21', 0, '000000000 101100000 010000110', 21, 18, 0],
  ['pure rank 19', 0, '110100000 001101111 110011110', 19, 24, 0],
  ['Xie 3.5', 0, '000011110 001001110 011000011', 19, 24, 18]
];

const indices = Array.from({length: 27}, (_, i) => i);
function coords(i) {
  return [Math.floor(i / 3) % 3, Math.floor(i / 9), i % 3];
}
function product(group, i, j) {
  if (group === 'C') return (i + j) % 27;
  const [a, b, c] = coords(i), [x, y, z] = coords(j);
  if (group === 'D') return 9 * ((b + y) % 3) + (i + j) % 9;
  if (group === 'E') return 9 * ((b + y) % 3) + 3 * ((a + x) % 3) + (c + z) % 3;
  const last = c + z - b * x + group * Math.floor((b + y) / 3);
  return 9 * ((b + y) % 3) + 3 * ((a + x) % 3) + (last + 6) % 3;
}
function checkGroup(group) {
  const table = indices.map(i => indices.map(j => product(group, i, j)));
  for (const i of indices) {
    assert.equal(table[i][0], i);
    assert.equal(table[0][i], i);
    assert.equal(new Set(table[i]).size, 27);
    for (const j of indices) for (const k of indices)
      assert.equal(table[table[i][j]][k], table[i][table[j][k]]);
  }
  return table;
}
function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a < 0n ? -a : a;
}
// Eliminate in both directions, retaining a possibly nonunit pivot.
function reduce(rows) {
  const pivots = [];
  for (const j of indices) {
    const r = pivots.length;
    const s = rows.findIndex((v, i) => i >= r && v[j] !== 0n);
    if (s < 0) continue;
    [rows[r], rows[s]] = [rows[s], rows[r]];
    const u = rows[r];
    for (const i of indices) if (i !== r && rows[i][j]) {
      const v = rows[i];
      const w = v.map((x, k) => u[j] * x - v[j] * u[k]);
      const g = w.reduce(gcd, 0n);
      rows[i] = g ? w.map(x => x / g) : w;
    }
    pivots.push(j);
  }
  assert(rows.slice(pivots.length).every(v => v.every(x => x === 0n)));
  return pivots;
}
function dot(u, v, cols) {
  let sum = 0n;
  for (const i of cols) sum += u[i] * v[i];
  return sum;
}
function checkKernel(name, rows, rank, n18, n24) {
  const solutions = [];
  const reduced = rows.map(v => v.slice());
  const pivots = reduce(reduced);
  assert.equal(pivots.length, rank);
  const free = indices.filter(j => !pivots.includes(j));
  const counts = Array(28).fill(0);
  const v = Array(27);
  outer: for (let m = 0; m < 3 ** free.length; m++) {
    let q = m;
    for (const j of free) {
      v[j] = BigInt(q % 3 - 1);
      q = Math.floor(q / 3);
    }
    for (const [r, j] of pivots.entries()) {
      const a = -dot(reduced[r], v, free), b = reduced[r][j];
      if (a !== b && a !== -b && a !== 0n) continue outer;
      v[j] = a / b;
    }
    assert(rows.every(row => dot(row, v, indices) === 0n));
    counts[v.filter(x => x !== 0n).length]++;
    solutions.push(v.slice());
  }
  const expected = Array(28).fill(0);
  expected[0] = 1;
  expected[18] = n18;
  expected[24] = n24;
  assert.deepEqual(counts, expected);
  console.log(name, {rank, assignments: 3 ** free.length, n18, n24});
  return solutions;
}

for (const [name, group, bits, rank, n18, n24] of examples) {
  const w = [...bits.replaceAll(' ', '')].map(c => 1n - 2n * BigInt(c));
  assert.equal(w.length, 27);
  checkKernel(name, checkGroup(group).map(p => p.map(i => w[i])), rank, n18, n24);
}

// The 216 exceptional candidates for H0 form a single automorphism orbit.
// Test this separately without using the Fourier matrices.
const G = checkGroup(0);
const translates = w => G.map(p => p.map(i => w[i]));
const seed = indices.map(i => {
  const [,y,z] = coords(i);
  return [[-1n,-1n,1n],[-1n,0n,1n],[-1n,1n,1n]][y][z];
});
const rows = translates(seed);
const pivots = reduce(rows);
assert.equal(pivots.length,8);
const free = indices.filter(j => !pivots.includes(j));
const nullRows = indices.map(() => Array(27).fill(0n));
const scale = pivots.reduce((s,j,i) => s*rows[i][j],1n);
for (const [t,k] of free.entries()) {
  nullRows[t][k] = scale;
  for (const [r,j] of pivots.entries())
    nullRows[t][j] = -rows[r][k] * (scale / rows[r][j]);
  assert(rows.every(u => dot(u,nullRows[t],indices) === 0n));
}
const solutions = checkKernel('H0 orbit seed (relation space)',nullRows,19,6,18);
const signatures = new Set();
const power = (a,k) => k === 0 ? 0 : k === 1 ? a : G[a][a];
let automorphisms = 0;
for (const a of indices) for (const b of indices) {
  const c = G[G[a][b]][power(G[b][a],2)];
  if (c === 0) continue;
  const perm = indices.map(i => {
    const [x,y,z] = coords(i);
    return G[G[power(a,x)][power(b,y)]][power(c,z)];
  });
  assert.equal(new Set(perm).size,27);
  for (const i of indices) for (const j of indices)
    assert.equal(perm[G[i][j]],G[perm[i]][perm[j]]);
  automorphisms++;
  signatures.add(solutions.map(v => perm.map(i => v[i]).join(',')).sort().join('|'));
}
assert.equal(automorphisms,432);
assert.equal(signatures.size,216);

// Assign all 19 free signs and solve for the remaining eight.
const ranks = {};
const w = Array(27);
outer: for (let mask = 0; mask < 2 ** free.length; ++mask) {
  for (const [t,k] of free.entries()) w[k] = mask & (1<<t) ? 1n : -1n;
  for (const [r,j] of pivots.entries()) {
    const a = -dot(rows[r],w,free), b = rows[r][j];
    if (a !== b && a !== -b) continue outer;
    w[j] = a / b;
  }
  assert(translates(seed).every(u => dot(u,w,indices) === 0n));
  const rank = reduce(translates(w)).length;
  ranks[rank] = (ranks[rank] || 0) + 1;
  assert(rank < 19);
}
assert.deepEqual(ranks,{1:2,3:18,7:36,9:72,13:54});
console.log({automorphisms,spaces:signatures.size,ranks});
