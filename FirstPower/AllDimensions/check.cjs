// Exact checks for Powers.md. Node 22, no dependencies.
'use strict'
const assert = require('node:assert/strict')
const seq = n => Array.from({length:n}, (_,i) => i)
const mod = (x,s) => (x%s+s)%s
const abs = x => x < 0n ? -x : x
const sup = a => a.reduce((p,x) => abs(x)>p ? abs(x) : p,0n)
const mass = a => a.reduce((p,x) => p+abs(x),0n)
function rank(rows,p) {
  const piv = new Map()
  for(const row of rows) {
    const v = Int32Array.from(row,x=>Number(BigInt(x)%BigInt(p)))
    for(let j=0; j<v.length; j++) if(v[j]) {
      const u=piv.get(j)
      if(!u) {
        let r=1
        while(mod(r*v[j],p)!==1) { r++; assert(r<p) }
        for(let k=j;k<v.length;k++) v[k]=(r*v[k])%p
        piv.set(j,v); break
      }
      const t=v[j]
      for(let k=j;k<v.length;k++) v[k]=(v[k]-t*u[k])%p
    }
  }
  return piv.size
}

// Field elements are encoded in ascending polynomial order.
// poly gives the coefficients of the reduction of X^r.
function setup(s,poly) {
  const r=poly.length, n=s**r, I=seq(n), J=seq(s)
  const digits=I.map(x=>seq(r).map(j=>Math.floor(x/s**j)%s))
  const dot=(a,b)=>digits[a].reduce((p,z,i)=>p+z*digits[b][i],0)%s
  const add=(a,b,c=1)=>digits[a].reduce((p,z,i)=>p+mod(z+c*digits[b][i],s)*s**i,0)
  const chain=[]
  let x=1
  for(let i=1;i<n;i++) {
    x=poly.reduce((p,z,j)=>p+mod((j?digits[x][j-1]:0)+z*digits[x][r-1],s)*s**j,0)
    chain.push(x)
  }
  assert.equal(x,1); assert(!chain.includes(0)); assert.equal(new Set(chain).size,n-1)
  const src=new Map()
  for(let i=1;i<chain.length;i++) src.set(add(chain[i],chain[i-1],-1),chain[i-1])
  const star=add(chain[0],1,-1)
  assert(chain.indexOf(star)>=2)
  src.set(star,0); assert.equal(src.size,n-1); assert(!src.has(0))

  const f=digits.map(q=>{
    const j=q.findLastIndex(t=>t!==0)
    return q[j]===1?1:q[j]===s-1?-1:0
  })
  function sign(a,b,t,c) {
    if(c) return a===0&&b===0&&(c===1||c===s-1) ?
      (c===1?1:-1)*(t===1?-1:1) : 1
    if(a) return (t+dot(b,src.get(a)))%s===0?-1:1
    return f[b] ? f[b]*((t+dot(b,1))%s===0?-1:1) : 1
  }
  const D=I.map(x=>{
    const y=add(x,1,-1), d=J.map(()=>0)
    for(const b of I) d[dot(b,y)]+=f[b]
    const i=digits[y].findIndex(z=>z!==0)
    if(x===1) assert(d.every(z=>z===0))
    else {
      const h=digits[y][i]
      assert.equal(d[h],s**i); assert.equal(d[s-h],-(s**i))
      assert.equal(d.filter(z=>z!==0).length,2)
    }
    return d
  })
  const A=BigInt(s)**BigInt(r*(n-1)-2*(n-1)/(s-1))
  const T=A*(s===3?2n:1n)
  // Compute lists [u conjugate(v_y)] from [-u conjugate(d_0)].
  // Forward steps divide by n and use actual Fourier sums, not their norms.
  function lists(seed) {
    const a=I.map(()=>null)
    a[chain[0]]=seed.map(z=>BigInt(z)*A)
    function advance(v,d,scale) {
      const out=J.map(t=>J.reduce((p,j)=>p-v[(t+j)%s]*BigInt(d[j]),0n))
      assert(out.every(z=>z%scale===0n))
      return out.map(z=>z/scale)
    }
    for(let i=1;i<chain.length;i++) a[chain[i]]=advance(a[chain[i-1]],D[chain[i-1]],BigInt(n))
    // d_(x_1) = d_0, hence v_0 is obtained by omitting the first
    // transition and keeping the steps at x_2,...,x_(index(star)-1).
    let v=a[chain[0]]
    for(let i=1;i<chain.indexOf(star);i++) v=advance(v,D[chain[i]],BigInt(n))
    a[0]=v
    assert.deepEqual(advance(v,D[0],BigInt(n)),a[star])
    return a
  }
  // A second computation starts at the terminal list with no use of A.
  // Solve each cyclic difference equation by walking around its single cycle.
  function back(terminal) {
    const Q=I.map(()=>null)
    Q[1]=terminal
    function solve(x,next) {
      const h=D[x].findIndex(z=>z>0), m=BigInt(n/D[x][h])
      const b=J.map(()=>0n)
      let k=0
      for(let i=1;i<=s;i++) {
        const j=(k+2*h)%s
        const value=b[k]-m*Q[next][(k+h)%s]
        if(i===s) assert.equal(value,0n)
        b[j]=value; k=j
      }
      const sum=b.reduce((a,z)=>a+z,0n)
      assert.equal(sum%BigInt(s),0n)
      return b.map(z=>z-sum/BigInt(s))
    }
    for(let i=n-3;i>=0;i--) Q[chain[i]]=solve(chain[i],chain[i+1])
    Q[0]=solve(0,star)
    return Q
  }
  const basis=J.slice(1).map(j=>{
    const q=lists(J.map(t=>D[0][mod(j-t,s)]-D[0][mod(-t,s)]))
    assert.deepEqual(q[1],J.map(t=>t===0?1n:t===j?-1n:0n))
    assert.deepEqual(q,back(q[1]))
    return q
  })
  assert.equal(sup(basis[0].flat()),T)
  // Up to a rotation and a sign every sum-zero list of weight four
  // with first moment zero mod s has this form.
  let min=null, count=0, joint=false
  for(const c of J.slice(1)) for(const d of J.slice(1)) {
    const v=lists(J.map(t=>+(t===0)+ +(t===(c+d)%s) - +(t===c) - +(t===d)))
    assert.deepEqual(v,back(v[1]))
    const size=mass(v.flat()), h=sup(v.flat())
    assert(h>=T)
    if(min===null||size<min) {min=size; joint=false}
    if(size===min && h===T) joint=true
    count++
  }
  assert(min<6n*A); assert.equal(count,(s-1)**2)
  if(s===3) {
    // Independent valuation computation in the Eisenstein integers.
    const ord=I.map(()=>0)
    const step=x=>2*r-1-2*digits[add(x,1,-1)].findIndex(z=>z!==0)
    for(let i=n-3;i>=0;i--) ord[chain[i]]=ord[chain[i+1]]+step(chain[i])
    ord[0]=ord[star]+step(0)
    assert.equal(min,ord.reduce((p,k)=>p+(k%2?4n:2n)*3n**BigInt(k>>1),0n))
    assert(joint)
  }
  return {s,n,poly,I,J,sign,dot,add,src,D,basis,T,min,joint}
}

// Full sign translate matrix and integral relation arrays. This check
// does not use a matrix block decomposition or a modular Fourier transform.
function full(q,L) {
  const {n,s,I,J,sign,dot,add,basis}=q
  const coords=I.flatMap(a=>I.flatMap(b=>J.flatMap(t=>seq(L).map(c=>[a,b,t,c]))))
  const index=(a,b,t,c)=>((a*n+b)*s+t)*L+c
  const rows=coords.map(([x,y,u,v])=>{
    const row=new Int8Array(coords.length)
    for(const [a,b,t,c] of coords) row[index(add(a,x),add(b,y),(u+t+dot(x,b))%s,(v+c)%L)]=sign(a,b,t,c)
    assert(row.every(x=>Math.abs(x)===1))
    return row
  })
  const relations=I.flatMap(x=>basis.map(U=>coords.map(([a,b,t])=>U[add(x,a)][(t+dot(b,x))%s])))
  for(const Q of relations) {
    for(const row of rows) {
      let z=0n
      for(let i=0;i<Q.length;i++) z+=row[i]===1?Q[i]:-Q[i]
      assert.equal(z,0n)
    }
  }
  const r=rank(rows,101)
  assert.equal(r,coords.length-relations.length)
  assert.equal(rank(relations,s),relations.length)
  assert.equal(sup(relations[0]),q.T)
  assert.equal(mass(relations[0]),BigInt(n*L)*q.min)
  console.log('Full translates:',rows.length,'rank mod 101:',r,'dot products:',rows.length*relations.length)
}


// Reconstruct every Fourier block from the signs over a splitting field.
// In the degree n blocks also test the actual entries at all frequencies.
// At the trivial extra character, v is checked using integral rotations.
function blocks(q,L,p,loss=[]) {
  const {n,s,I,J,sign,dot,add,src,D,basis}=q, C=seq(L)
  assert.equal((p-1)%s,0)
  for(let a=2;a*a<=p;a++) assert(p%a!==0)
  const z=seq(p).find(u=>u>1 && BigInt(u)**BigInt(s)%BigInt(p)===1n)
  assert(z)
  const pow=J.map(j=>Number(BigInt(z)**BigInt(j)%BigInt(p)))
  const fibers=C.map(c=>I.map(a=>I.map(b=>{
    const w=J.map(t=>sign(a,b,t,c))
    return J.map(h=>J.reduce((v,t)=>v+w[t]*pow[t*h%s],0)%p)
  })))
  let total=0
  for(const j of C) for(const h of J) {
    const Q=I.map(a=>I.map(b=>C.reduce((v,c)=>v+pow[j*c%s]*fibers[c][a][b][h],0)%p))
    if(h===0) {
      const left=I.map(y=>I.map(a=>I.reduce((v,b)=>v+Q[a][b]*pow[dot(b,y)],0)%p))
      for(const xi of I) for(const y of I) {
        const e=I.reduce((v,a)=>v+left[y][a]*pow[dot(xi,a)],0)%p
        assert(e!==0,'vanishing linear block at chosen modulus')
        total++
      }
      continue
    }
    const R=I.map(()=>Array(n).fill(0))
    for(const x of I) for(const a of I) {
      const actual=I.reduce((v,b)=>v+Q[a][b]*pow[h*dot(x,b)%s],0)%p
      let f=a===0 ? J.reduce((v,t)=>v+D[x][t]*pow[t*h%s],0) : (src.get(a)===x?n:0)
      if(!a&&j) f+=pow[h]*(pow[j]-pow[s-j])
      assert((actual+2*f)%p===0)
      R[x][add(x,a)]=actual
    }
    const r=rank(R,p)
    assert.equal(r,j===0 || loss.some(([u,v])=>u===h && v===j) ? n-1 : n)
    total+=r*n
  }
  assert.equal(total,L*s*n*n-(s-1+loss.length)*n)
  for(const U of basis) for(const x of I) for(const t of J) {
    let e=J.reduce((v,j)=>v+BigInt(D[x][j])*U[x][(t+j)%s],0n)
    for(const [a,y] of src) if(y===x) e+=BigInt(n)*U[add(x,a)][t]
    assert.equal(e,0n)
  }
  console.log('All blocks: g =',L*s*n*n,'rank mod',p,'=',total)
}
function smallTable() {
  const shift=v=>v.map((x,i)=>x-v[mod(i-2,5)])
  for(const [c,d,row] of [[1,1,[2n,4n,6n,8n]],[1,2,[1n,4n,6n,12n]],[2,2,[2n,4n,8n,16n]]]) {
    const P=seq(5).map(t=>BigInt(+(t===0)+ +(t===(c+d)%5)- +(t===c)- +(t===d)))
    assert.deepEqual([sup(P),mass(P),mass(shift(P)),mass(shift(shift(P)))],row)
  }
  console.log('All three weight-four types checked')
}
smallTable()
for(const [s,f,p,c,joint] of [
  [3,[1,1],1009,159471n,true],
  [3,[2,1,0],1009],
  [5,[3,1],3001,773708578398430880281674275n,true],
  [5,[2,2],3001,817361878519261182414228925n,false],
  [5,[2,1,0],0],
  [7,[4,1],1009]
]) {
  const q=setup(s,f), degree=BigInt(q.n)*q.min/2n
  if(c!==undefined) { assert.equal(degree,c); assert.equal(q.joint,joint) }
  if(q.n===9) { assert.equal(q.T,13122n); assert.equal(3n*degree,478413n) }
  if(q.n===25) assert.equal(q.T,5n**36n)
  console.log('s =',s,'reduction =',f,'early power reaches minimum:',q.joint)
  for(const L of [1,s]) {
    if(p) blocks(q,L,p)
    if(q.n===9) full(q,L)
  }
}

// In this example two extra blocks drop rank only after reduction mod 101.
// Retain this diagnostic so the two modular ranks cannot be confused.
blocks(setup(5,[3,1]),5,101,[[4,2],[4,3]])
