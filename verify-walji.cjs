'use strict'
// Local arithmetic checks for the finite examples in WaljiDensity.md.
// Only finite permutations, matrix actions, and exact integer counts are used.
const assert = require('node:assert/strict')
const seq = n => Array.from({length:n}, (_,i) => i)
const mod = (i,p=3) => ((i % p)+p)%p
const permutations = a => a.length ? a.flatMap(x =>
  permutations(a.filter(y=>y!==x)).map(p => [x,...p])) : [[]]
const product = (p,q) => q.map(i=>p[i])
const inverse = p=>p.map((_,i)=>p.indexOf(i))
const key = p=>p.join(',')
function order(p) {
  let q=p, j=1
  while (q.some((x,i)=>x!==i)) { q=product(p,q); j++ }
  return j
}
function generated(one,gens,mul=product) {
  const elements=[one], keys = new Set([key(one)])
  for (const p of elements) for (const g of gens) {
    const x=mul(p,g)
    if (!keys.has(key(x))) { elements.push(x); keys.add(key(x)) }
    assert.ok(elements.length<10000)
  }
  return elements
}
function counts(data) {
  const c = {}
  for (const a of data) c[a]=(c[a]||0)+1
  return c
}
function alternating(n) {
  return permutations(seq(n)).filter(p=>{
    let parity=0
    p.forEach((x,i)=>p.slice(i+1).forEach(y=>{if(x>y) parity^=1}))
    return !parity
  })
}
// Projective action on the eight points of the projective line.
function projective7() {
  const result=new Map()
  for (const a of seq(7)) for (const b of seq(7))
    for (const c of seq(7)) for (const d of seq(7)) {
      if (mod(a*d-b*c,7)!==1) continue
      const p = seq(8).map(x=>{
        const t=x===7 ? a : a*x+b, u=x===7 ? c : c*x+d
        return u%7===0 ? 7 : seq(7).find(y=>mod(y*u-t,7)===0)
      })
      assert.equal(new Set(p).size,8)
      result.set(key(p),p)
    }
  return [...result.values()]
}
for(const [name,G,row] of [
  ['A5',alternating(5),{1:1,2:15,3:20,5:24}],
  ['A6',alternating(6),{1:1,2:45,3:80,4:90,5:144}],
  ['PSL2(7)',projective7(),{1:1,2:21,3:56,4:42,7:48}]
]) {
  assert.deepEqual(counts(G.map(order)),row)
  for (const g of G.filter(g=>[3,4].includes(order(g)))) {
    const h=inverse(g)
    assert.ok(G.some(x=>key(product(x,g))===key(product(h,x))))
  }
  console.log(name,'elements by order',row,'inversion checks passed')
}
// Exact monomial actions on e_j labelled by a sixth root of unity.
const J=[]
for(const p of permutations(seq(3))) for (const a of seq(3))
  for(const b of seq(3)) for (const e of [0,1]) J.push({p,d:[a,b,mod(-a-b)],e})
const matrix = (g,twist) => seq(18).map(n=>{
  const j=g.p[Math.floor(n/6)]
  return 6*j+mod(n%6+2*g.d[j]+3*twist*g.e,6)
})
function tr(g,twist) {
  // coefficients on 1, omega
  const x=[0,0], sign = twist && g.e ? -1 : 1
  g.p.forEach((j,i)=>{
    if(j!==i)return
    const w=[[1,0],[0,1],[-1,-1]][g.d[j]]
    x[0]+=sign*w[0]; x[1]+=sign*w[1]
  })
  return x
}
const norm2=([a,b])=>a*a+b*b-a*b
const cosets=seq(3).map(i=>J.find(g=>g.p[0]===i && !g.e && g.d.every(x=>!x)))
let mismatch=0
for(const g of J) if (key(tr(g,0))!==key(tr(g,1))) mismatch++
assert.equal(mismatch,30)
for (const t of [0,1]) {
  assert.equal(J.reduce((sum,g)=>sum+norm2(tr(g,t)),0),108)
  const all=J.map(g=>matrix(g,t)), G=generated(seq(18),all)
  assert.equal(G.length,new Set(all.map(key)).size)
  assert.equal(G.length,t?108:54)
  const comms=[]
  for (const x of G) for (const y of G)
    comms.push(product(product(x,y),inverse(product(y,x))))
  const derived=generated(seq(18),[...new Map(comms.map(x=>[key(x),x])).values()])
  assert.equal(derived.length,27)
  assert.equal((G.length/derived.length)%3===0,false)
  for(const g of J) {
    const m=matrix(g,t)
    for (const a of seq(3)) for(const b of seq(3)) {
      const u=product(inverse(matrix(cosets[a],t)),product(m,matrix(cosets[b],t)))
      assert.equal(u[0]<6, g.p[b]===a)
      if(u[0]<6) assert.equal(u[0],m[6*b]%6)
    }
  }
  console.log('J twist',t,'image',G.length,'derived',derived.length,'coset columns verified',J.length*3)
}
console.log('J disagreements',mismatch,'of',J.length)
// Hessian example. Compute the action on the basis X^a Z^b of End(C^3)
// with one extra coordinate for the exponent of omega.
// (X^a Z^b)(X^d Z^e) = omega^(bd) X^(a+d) Z^(b+e).
const action = f=>seq(27).map(j=>{
  const a=Math.floor(j/9), b=Math.floor(j/3)%3, c=j%3
  const [u,v,w]=f(a,b,c)
  return 9*mod(u)+3*mod(v)+mod(w)
})
const H = generated(seq(27),[
  action((a,b,c)=>[a,b,c-b]),
  action((a,b,c)=>[a,b,c+a]),
  action((a,b,c)=>[-b,a,c-a*b]),
  action((a,b,c)=>[a,a+b,c+a*(a-1)/2])
])
assert.equal(H.length,216)
const square = g=>{
  const bins=[0,0,0]
  for(let j=0;j<27;j+=3) if(g[j]-g[j]%3===j) bins[g[j]%3]++
  assert.equal(bins[1],bins[2])
  return bins[0]-bins[1]
}
const dist=counts(H.map(square))
assert.deepEqual(dist,{0:56,1:135,3:24,9:1})
console.log('Hessian projective image',H.length,'squared trace counts',dist,'twist disagreement',H.length-dist[0],'of',2*H.length)


// Explicit field example. Verify the coefficients and both prescribed reductions.
const mulPoly=(f,g)=>{
  const a=Array(f.length+g.length-1).fill(0)
  for (const [i,x] of f.entries()) for (const [j,y] of g.entries()) a[i+j]+=x*y
  return a
}
const f=seq(9).reduce((h,j)=>mulPoly(h,[-j,1]),[12,0,12])
f[0]-=22
f[11]-=11
assert.equal(f[11],1)
assert.ok(f.slice(0,11).every(y=>y%2===0))
assert.equal(mod(f[0],4),2)
assert.ok(seq(11).every(j=>mod(j*j+1,11)!==0))
const roots=seq(11).filter(j=>f.reduceRight((x,y)=>mod(j*x+y,11),0)===0)
assert.deepEqual(roots,seq(9))
console.log('Degree 11 polynomial, coefficients in ascending order',f,'linear roots modulo 11',roots)
// The degree-seven example. Check the class count and the dimension sum.
const P=projective7(), classes=new Map()
for (const g of P) {
  const orbit=new Set(P.map(h=>key(product(product(h,g),inverse(h)))))
  classes.set([...orbit].sort()[0],orbit.size)
}
const sizes=[...classes.values()].sort((x,y)=>x-y)
assert.deepEqual(sizes,[1,21,24,24,42,56])
const dims=[]
for (let a=3;a<=9;a++) for(let b=a;b<=9;b++)
  for(let c=b;c<=9;c++) for(let d=c;d<=9;d++)
    if(a*a+b*b+c*c+d*d===118) dims.push([a,b,c,d])
assert.deepEqual(dims,[[3,3,6,8]])
console.log('PSL2(7) class sizes',sizes,'remaining degrees',dims[0])
