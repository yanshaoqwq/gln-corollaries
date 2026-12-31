// Independent enumeration using primitive Eisenstein rows and a height bound.
// node height.cjs
'use strict';
const assert = require('node:assert/strict');
const fs3 = [0,1,2];
const lambda = [1,-1], powers = [[1,0],[0,1],[-1,-1]];
const add = ([a,b],[c,d]) => [a+c,b+d];
const mul = ([a,b],[c,d]) => [a*c-b*d,a*d+b*c-b*d];
const conj = ([a,b]) => [a-b,-b];
const norm = ([a,b]) => a*a-a*b+b*b;
const ring = [];
for (let a=-7; a<=7; a++) for (let b=-7; b<=7; b++)
  if (norm([a,b]) <= 36) ring.push([a,b]);
const units = ring.filter(x => norm(x) === 1);
// Exactly one unit multiple has first nonzero coordinate in this 60-degree sector.
const canonical = ([a,b]) => a > b && b >= 0;
function primitive(v) {
  const bound = Math.min(...v.map(norm).filter(Boolean));
  return !ring.some(x => {
    const n = norm(x);
    if (n <= 1 || n > bound) return false;
    return v.every(z => mul(z,conj(x)).every(a => a % n === 0));
  });
}
for (const x of ring) if (norm(x))
  assert.equal(units.filter(u => canonical(mul(u,x))).length, 1);
const lists = Array.from({length:37}, () => []);
for (const a of ring) for (const b of ring) for (const c of ring) {
  const n = norm(a)+norm(b)+norm(c);
  if (n && n<=36 && canonical([a,b,c].find(z => norm(z)))) lists[n].push([a,b,c]);
}

// For the nine Eisenstein coefficients D, the fibre with sum k is
// (a+s,b+s,s), s=(k-a-b)/3. The following tests integrality and the cube.
function weight([a,b],k) {
  const s = (k-a-b)/3;
  if (!Number.isInteger(s) || Math.max(Math.abs(s),Math.abs(a+s),Math.abs(b+s)) > 1) return -1;
  return (a+s)**2+(b+s)**2+s*s;
}
const partitions = [
  (x,y) => y, (x,y) => x, (x,y) => (x+y)%3, (x,y) => (x+2*y)%3
].map(f => fs3.map(j => Array.from({length:9}, (_,i) => i)
  .filter(i => f(i%3,Math.floor(i/3)) === j)));

function count(D, tables) {
  const z = D.map(u => weight(u,0));
  if (z.every(a => a >= 0)) tables[0][z.reduce((a,b) => a+b)] += 6;
  for (let d=0; d<4; ++d) {
    const allowed = partitions[d].map(group => {
      const choices = [];
      for (let k=-3; k<=3; ++k) {
        const w = group.map(i => weight(D[i],k));
        if (w.every(a => a >= 0)) choices.push([k,w[0]+w[1]+w[2]]);
      }
      return choices;
    });
    for (const [i,a] of allowed[0]) for (const [j,b] of allowed[1])
      for (const [k,c] of allowed[2]) if (i+j+k === 0) tables[1+d][a+b+c] += 6;
  }
}

function inverse(e,h,q,tables) {
  const D = [];
  for (const y of fs3) {
    const col = fs3.map(t => {
      const u = mul(mul(lambda,q[t]),h[(t+y)%3]);
      return e && t+y>=3 ? mul(powers[2],u) : u;
    });
    for (const x of fs3) {
      const [a,b] = add(col[0],add(mul(powers[x],col[1]),mul(powers[(2*x)%3],col[2])));
      if (a%3 || b%3) return;
      const v = [a/3,b/3];
      if (norm(v)>4) return;
      D.push(v);
    }
  }
  count(D,tables);
}

const tables = Array.from({length:5}, () => Array(28).fill(0));
const wanted = [
  {'19,6,0':30312,'19,6,18':216,'19,24,0':648,'19,24,18':108,'21,18,0':108},
  {'19,6,0':31392,'19,6,18':81,'19,24,0':189,'21,18,0':27}
];
for (const e of [0,1]) {
  const summary = {};
  let lines = 0, trials = 0;
  for (let H=1; H<=18; H++) for (const h of lists[H]) if (primitive(h)) {
    lines++;
    for (const table of tables) table.fill(0);
    for (let Q=1; H*Q<=36; Q++) for (const q of lists[Q]) {
      trials++;
      inverse(e,h,q,tables);
    }
    for (const [d,c] of tables.entries()) {
      if (d) c[18] += 6; // D=0, with three constant fibres on each level
      if (c.slice(0,18).some(Boolean) || !c[18]) continue;
      assert.equal(c.reduce((a,b) => a+b),c[18]+c[24]);
      const k = [d ? 19 : 21,c[18],c[24]].join();
      summary[k] = (summary[k] || 0)+1;
    }
  }
  assert.equal(lines,7977);
  assert.equal(trials,893457);
  assert.deepEqual(summary,wanted[e]);
  console.log({e,lines,trials,summary});
}
