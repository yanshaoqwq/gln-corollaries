// Run with Node.js. Integer checks on the sign arrays in FirstPower.md.
'use strict'
const assert = require('node:assert/strict')
function parity(t) {
  let p = 0
  while (t) { t &= t - 1; p ^= 1 }
  return p
}
const sign = t => parity(t) ? -1 : 1
function transform(f) {
  const a = [...f]
  for (let h = 1; h < a.length; h *= 2)
    for (let j = 0; j < a.length; j++) if (!(j & h))
      [a[j],a[j+h]] = [a[j]+a[j+h],a[j]-a[j+h]]
  return a
}
const abs = x => x < 0n ? -x : x
function gcd(x,y) {
  while (y) [x,y] = [y,x%y]
  return abs(x)
}
const table = [
  [3, 0xb, [0,1], 4n, 36n],
  [4, 0x13, [0,1,5,6,8,9], 1n<<12n, 58792n],
  [5, 0x25, [2,3,4,6,7,8,10,11,12,13,15,16,17,18,21,22,23,28,29,31], 1n<<58n, 5353251950733595280n]
]
// Base in 12 bits, followed by the four-point lifts of Section 6.1.
function base() {
  const q = Array.from({length:4096},(_,i)=>sign((i&63) & (i>>6)))
  const good=q.map((a,b)=>a*sign(b&1)===1?b:-1).filter(x=>x>=0)
  assert.equal(good.length,2080)
  const S = new Set([0,65])
  for(let i=1;i<12;i++) S.add(1<<i)
  const span=new Set([0])
  let anchor=-1
  for(const b of good) if(!S.has(b)) {
    if(anchor<0) { anchor=b; S.add(b); continue }
    if(!span.has(b^anchor)) {
      S.add(b)
      for(const t of [...span]) span.add(t^b^anchor)
      if(span.size===4096) break
    }
  }
  assert.equal(S.size,26)
  for(const b of good) if(S.size<32) S.add(b)
  for(const b of S) { assert.equal(q[b]*sign(b&1),1); q[b]*=-1 }
  const lines=[]
  for(let b=0;b<64;b+=2) if(q[b]===1 && q[b+1]===1) lines.push(b)
  assert(lines.length>=4)
  return [q,lines]
}
function testLifts(last) {
  let [f,lines]=base()
  let previous=null
  for(let r=12;r<=last;r++) {
    const n=1<<r,d=transform(f)
    assert.equal(d[1],0)
    let logSum=0
    for(let x=0;x<n;x++) if(x!==1) {
      assert(Math.abs(d[x])<n)
      if(!previous || x<n/2) assert(Math.abs(d[x])>=8)
      else assert.equal(Math.abs(d[x]),4)
      if(previous && x<n/2) assert(Math.abs(d[x])<=4*Math.abs(previous[x]))
      logSum+=Math.log2(Math.abs(d[x]))
    }
    assert(logSum<7*n)
    if(r===last) break
    const a=r===12 ? lines[0] : lines[2+(r%2)]
    const b=r===12 ? lines[1] : a+(n>>1)
    const lift=f.concat(f)
    for(const x of [a,a+1,b,b+1]) {
      assert.equal(f[x],1)
      lift[x]=(x===b+1 ? -1 : 1)
      lift[x+n]=-lift[x]
    }
    f=lift; previous=d
  }
  console.log('Base and lifts checked for 12 <= r <=',last)
}
// Fraction-free determinants for an independent kernel computation.
function det(M) {
  const B=M.map(row=>row.map(BigInt))
  let den=1n,sgn=1n
  for(let h=0;h<B.length-1;h++) {
    const k=B.findIndex((row,j)=>j>=h && row[h]!==0n)
    if(k<0) return 0n
    if(k!==h) { const tmp=B[k]; B[k]=B[h]; B[h]=tmp; sgn=-sgn }
    for(let i=h+1;i<B.length;i++) for(let j=h+1;j<B.length;j++) {
      const num=B[h][h]*B[i][j]-B[i][h]*B[h][j]
      assert.equal(num%den,0n); B[i][j]=num/den
    }
    den=B[h][h]
  }
  return sgn*B.at(-1).at(-1)
}
function minors(I,w,v,d,degree,wantDegree) {
  const F=I.map(i=>I.map(j=>I.reduce((s,b)=>s+sign(i&b)*w[i^j][b],0)))
  assert.deepEqual(F.map((row,i)=>row[i]),d)
  const B=F.filter((_,i)=>i!==1)
  const z=I.map(k=>BigInt((-1)**k)*det(B.map(row=>row.filter((_,j)=>j!==k))))
  const a=z.reduce(gcd,0n)
  assert(a>0n); assert(z[2]!==0n)
  const c=z[2]*v[2]<0n?-a:a
  assert.deepEqual(z.map(t=>t/c),v)
  assert.equal(degree,wantDegree)
  assert.equal(abs(v[I.find(i=>v[i]%2n!==0n)]),1n)
}

function run(r,poly,mask,want,wantDegree) {
  const n=1<<r, N=BigInt(n), I=Array.from({length:n},(_,x)=>x)
  const f=mask ? I.map(x=>mask.includes(x) ? -1 : 1) : base()[0]
  const d=transform(f)
  assert.equal(d[1],0)
  assert(d[0]!==0 && d.every(z=>Math.abs(z)<n))
  if (!mask) {
    assert.equal(r,12); assert.equal(d.filter(z=>!z).length,1)
  }
  const X=[]
  let x=1
  for (let j=0;j<n-1;j++) {
    x=(2*x) ^ (x>=n/2 ? poly : 0)
    X.push(x)
  }
  assert(!X.includes(0)); assert.equal(x,1); assert.equal(new Set(X).size,n-1)
  const src=Array(n).fill(-1)
  for (let j=0;j<n-2;j++) {
    const a=X[j]^X[j+1]
    assert.equal(src[a],-1); src[a]=X[j]
  }
  const aStar=1^X[0]
  assert.equal(src[aStar],-1); src[aStar]=0
  assert(src.slice(1).every(i=>i>=0))
  // Solve the recurrence with a common denominator, then divide out the content.
  let t=N**BigInt(n-2)
  const v=I.map(()=>0n)
  v[X[0]]=t
  for(let j=0;j<n-2;j++) {
    const z=-BigInt(d[X[j]])*t
    assert.equal(z%N,0n); t=z/N; v[X[j+1]]=t
  }
  const c=BigInt(d[0])
  for (const i of I) v[i]*=c
  v[0]=-N*(v[aStar]/c)
  const content=v.reduce(gcd,0n)
  for(const i of I) v[i]/=content
  assert.deepEqual(I.filter(i=>v[i]%2n!==0n),[X.find(y=>!d[y])])
  const height=v.reduce((h,x)=>abs(x)>h?abs(x):h,0n)
  const degree=N*v.reduce((s,x)=>s+abs(x),0n)/2n
  if(want) assert.equal(height,want)
  if (r<=10) {
    // Rebuild all Pauli coefficients. Orthogonality is tested in the sign array
    // as well as by the matrix equation. The finite examples include extra zeros.
    const w=I.map(a=>a ? I.map(b=>sign(src[a]&b)) : f)
    const F=I.map(()=>I.map(()=>0))
    for(const a of I) {
      const diag=transform(w[a])
      for(const i of I) F[i][i^a]=diag[i]
    }
    for(const i of I) {
      assert.equal(F[i][i],d[i])
      assert.equal(F[i].reduce((s,z,j)=>s+BigInt(z)*v[j],0n),0n)
      if(i!==1) assert.equal(F[i].filter(z=>z===n).length,1)
      else assert(F[i].every(z=>z===0))
    }
    if(mask) {
      minors(I,w,v,d,degree,wantDegree)
      // R(c,e) R(a,b) = (-1)^(c.b) R(a+c,b+e).
      // Check every translate against every proposed basis relation using
      // a direct dot product, independent of the Walsh transform.
      for (const i of I) for (const c of I) for (const e of I) {
        let z=0n
        for(const a of I) {
          let s=0
          for(const b of I) s+=w[a][b]*sign(c&b)*sign(i&(b^e))
          z+=BigInt(s)*v[i^a^c]
        }
        assert.equal(z,0n)
      }
      // Over an odd field the rank of the actual translates gives a lower
      // bound on their rational rank. Independent kernel rows give the upper.
      const p=101, piv=new Map()
      for (const c of I) for (const e of I) {
        const row=new Int32Array(n*n)
        for(const a of I) for(const b of I)
          row[(a^c)*n+(b^e)]=w[a][b]*sign(c&b)
        for(let j=0;j<row.length;j++) if(row[j]) {
          if(!piv.has(j)) {
            let inv=1
            while ((row[j]*inv-1)%p) inv++
            for(let k=j;k<row.length;k++) row[k]=(row[k]*inv)%p
            piv.set(j,row); break
          }
          const u=row[j], q=piv.get(j)
          for(let k=j;k<row.length;k++) row[k]=(row[k]-q[k]*u)%p
        }
      }
      assert.equal(piv.size,n*n-n)
    }
  }
  const show=z=>String(z).length>70 ? String(z).length+' digits' : String(z)
  console.log('r =',r,'g =',n*n,'first power =',show(height),'first codimension =',show(degree))
}
for(const a of table) run(...a)
run(12,0x1053)
testLifts(18)
