// Run with node verify-cubics.cjs. Finite checks for MonogenicCubics.md and related identities.
// Uses only fixed small test inputs. No network, files or dependencies.
'use strict'
const assert = require('node:assert/strict')
const mod = (z, m) => ((z % m) + m) % m
const range = (lo, hi) => Array.from({length: hi-lo+1}, (_, i) => lo+i)
const small = range(-3, 3)
// Integer equality identifies the two signed zeros of JavaScript Numbers.
function equalInt(a,b) {
  assert.ok(typeof a === 'bigint' || Number.isSafeInteger(a))
  assert.ok(typeof b === 'bigint' || Number.isSafeInteger(b))
  assert.ok(a === b, String(a)+' vs '+String(b))
}
const disc = (a,b,c) => a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
const coord = (a,b,c) => [4*(a*a-3*b)+0,4*(2*a**3-9*a*b+27*c)+0]
const value = (a,b,c,r) => ((r+a)*r+b)*r+c
const derivative = (a,b,r) => (3*r+2*a)*r+b
let algebra=0, index=0, cusp=0, local=0, forms=0, phase=0, phaseNonunit=0

// Translation, centered invariants and the power basis determinant.
for (const a of small) for (const b of small) for (const c of small) {
  const [x,y]=coord(a,b,c)
  equalInt(x**3-y*y,432*disc(a,b,c))
  assert.deepEqual(coord(-a,b,-c),[x, y===0 ? 0 : -y])
  for (const r of small) {
    const coeffs=[3*r+a, derivative(a,b,r),value(a,b,c,r)]
    assert.deepEqual(coord(...coeffs),[x,y])
    equalInt(disc(...coeffs),disc(a,b,c))
    algebra++
  }
  for (const n of range(1,5)) for (const s of small) {
    // beta = s alpha + n alpha^2. Reduce alpha^3 and alpha^4.
    const b1=-2*s*n*b+n*n*(a*b-c), b2=s*s-2*s*n*a+n*n*(a*a-b)
    const m=s-n*a
    equalInt(s*b2-n*b1,m**3+a*m*m*n+b*m*n*n+c*n**3)
    index++
  }
}

// Auxiliary cubic and quartic identities, including both signs of the perturbation.
for (const t of range(1,7)) for (const q of range(1,7))
for (const z of small) for (const e of small) {
  const x=t*t, y=t**3+e, p=q*t+z
  const B=p*p-q*q*x, C=p**3-3*p*q*q*x+2*q**3*y, F=4*p*C-3*B*B
  equalInt(B,2*q*t*z+z*z)
  equalInt(C,(3*q*t+z)*z*z+2*q**3*e)
  equalInt(F,(4*q*t+z)*z**3+8*p*q**3*e)
  equalInt(mod(C-p**3,q*q),0)
  equalInt(mod(F-p**4,q*q),0)
  equalInt(mod(BigInt(C)**4n-BigInt(F)**3n,BigInt(q*q)),0n)
  cusp++
}

// For each fixed trace and p, enumerate a complete (b,c) box modulo p^2.
// The repeated residue is unique whenever the local obstruction occurs.
const totals={}
for (const a of [-1,0,1]) for (const p of [2,3,5,7,11,13]) {
  let bad=0
  const typeCounts=Array(5).fill(0)
  const d=p*p
  for (let b=0;b<d;b++) for (let c=0;c<d;c++) {
    let r0=-1
    for (let r=0;r<p;r++) {
      if (mod(derivative(a,b,r),p) || mod(value(a,b,c,r),d)) continue
      equalInt(r0,-1)
      r0=r
      equalInt(mod(disc(a,b,c),d),0)
      if (p>3) {
        const [x,y]=coord(a,b,c), R=6*r+2*a
        equalInt(mod(x-R*R,p),0)
        equalInt(mod(R**3-3*R*x+2*y,d),0)
      }
    }
    if (r0===-1) {
      let roots=0, multiple=false
      for (let r=0;r<p;r++) if (!mod(value(a,b,c,r),p)) {
        roots++
        if (!mod(derivative(a,b,r),p)) multiple=true
      }
      const kind=multiple ? (roots===2 ? 3 : 4) : (roots===3 ? 0 : roots===1 ? 1 : 2)
      typeCounts[kind]++
    }
    bad+=Number(r0!==-1)
    local++
  }
  equalInt(bad,d)
  if (!totals[p]) totals[p]=[0,0,0,0,0]
  typeCounts.forEach((z,i)=>totals[p][i]+=z)
}
for (const key of Object.keys(totals)) {
  const p=Number(key)
  const denom=3*(p**4-p**2)
  const table=[[p-2,6*(p+1)],[p,2*(p+1)],[1,3],[p-1,p*(p+1)],[1,p*(p+1)]]
  table.forEach(([n,d],i)=>equalInt(totals[p][i]*d,denom*n))
}

// The index form after the normalization uv=CE.
for (const B of small) for (const C of small)
for (const E of small) for (const F of small)
for (const i of range(-2,2)) for (const j of range(-2,2)) {
  equalInt(i*(C*i*i+F*j*j)-j*(B*i*i+E*j*j),
               C*i**3-B*i*i*j+F*i*j*j-E*j**3)
  forms++
}

// Check the congruences for the dual phase including the g>1 cases, varying r over all lifts.
// Each pair [d,g] has d squarefree, g | d and (d,6)=1.
for (const [d,g] of [[1,1],[5,1],[5,5],[7,1],[7,7],[35,1],[35,5],[35,7],[35,35],[55,5],[55,11]]) {
  const b=d/g
  for (const l of range(1,20)) {
    const k=g*l, N=27*g*l*l
    const inv=range(0,N-1).find(v=>mod(v*b*b-1,N)===0)
    if (inv===undefined) continue
    for (const j of range(-22,22)) {
      const m=g*j
      let count=0
      for (let r=0;r<d;r++) {
        if (mod(2*m-3*k*r,d)) continue
        count++
        const u=4*j**3+27*l*l*(l*r**3-j*r*r)
        equalInt(u,(2*j-3*l*r)**2*(j+3*l*r))
        equalInt(mod(u,b*b),0)
        const reduced=mod(inv*mod(4*j**3+27*l*l*(l*(r%g)**3-j*(r%g)**2),N),N)
        equalInt(mod(u/(b*b),N),reduced)
        const original=4*m**3+27*k*k*(k*r**3-m*r*r)
        equalInt(mod(original-reduced*g**3*b*b,27*k*k*d*d),0)
        phase++
        phaseNonunit+=Number(g>1)
      }
      equalInt(count,g)
    }
  }
}
console.log({algebra,index,cusp,local,indexForm:forms,phase,phaseNonunit,localRatios:5*Object.keys(totals).length})
