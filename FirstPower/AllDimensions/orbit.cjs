// Section 2 on a signed transitive orbit with nontrivial stabilizer.
// Coordinates are the 120 ordered triples of distinct letters of S_6.
// Work on its standard module twisted by sign in the basis e_i-e_6.
'use strict'
const assert=require('node:assert/strict')
const I=[0,1,2,3,4,5], J=I.slice(0,5)
function perms(a) {
  return a.length?a.flatMap(i=>perms(a.filter(j=>i!==j)).map(p=>[i,...p])):[[]]
}
function sign(x) {
  let z=1
  for(let i=0;i<x.length;i++) for(let j=0;j<i;j++) if(x[j]>x[i]) z=-z
  return z
}
const G=perms(I)
const reps=G.filter(x=>x[0]<x[1] && x[1]<x[2])
assert.equal(reps.length,120)
function mat(f) {return J.map(i=>J.map(j=>BigInt(f(i,j))))}
function rho(x) {return mat((i,j)=>sign(x)*(+(i===x[j])- +(i===x[5])))}
function add(A,B,t=1n) {return mat((i,j)=>A[i][j]+t*B[i][j])}
const W=reps.reduce((M,x)=>add(M,rho(x),BigInt(sign(x)*(x[5]===5?-1:1))),mat(()=>0))
const one=rho(I)
const B=x=>add(one,rho(x),-BigInt(sign(x)))
const B1=B([1,0,2,3,4,5]),B2=B([0,2,1,3,4,5]),C=B([1,2,0,3,4,5])
const terms=perms(J).map(q=>[q,BigInt(sign(q))])
function det(M) {
  let a=0n
  for(const [q,t] of terms) {
    let b=t
    for(const j of J) b*=M[j][q[j]]
    a+=b
  }
  return a
}
// Inclusion-exclusion gives the squarefree coefficient. If C is used
// twice the coefficient for a single variable squared is half of it.
function coefficient(ms) {
  function rec(i,M) {
    if(i===ms.length) return det(M)
    return rec(i+1,add(M,ms[i]))-rec(i+1,M)
  }
  return rec(0,mat(()=>0))
}
for(const grouped of [false,true]) {
  const a=reps.map(x=>{
    const v=coefficient([W,grouped?C:B1,grouped?C:B2,one,rho(x)])
    if(grouped) assert(v%2n===0n)
    return grouped?v/2n:v
  })
  assert(a[0]!==0n)
  // Check the relation using the translates of the scalar sign row.
  // In this orientation xw on coordinate r is sign(x) sign(r)
  // times -1 or 1 according as r(6) equals x(6) or not.
  for(const x of G) {
    let z=0n
    for(const [i,r] of reps.entries())
      z+=a[i]*BigInt(sign(x)*sign(r)*(r[5]===x[5]?-1:1))
    assert.equal(z,0n)
  }
  console.log('S6: ranks',grouped?'2':'1+1','coefficient at identity',a[0].toString(),
    'nonzero entries',a.filter(x=>x!==0n).length,'orthogonal to',G.length,'translates')
}
