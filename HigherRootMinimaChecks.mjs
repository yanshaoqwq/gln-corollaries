// Independent finite checks for the explicit examples. Run with Node 22.
import assert from 'node:assert/strict'
const range = n => Array.from({length:n},(_,i)=>i)
const mod = (x,m) => ((x%m)+m)%m
const sf = j => {
  for(let d=2;d*d<=j;d++) if(j%(d*d)===0) return false
  return true
}
function table(n,product) {
  const t=range(n).map(i=>range(n).map(j=>product(i,j)))
  const elems=range(n)
  for (const i of elems) {
    assert.equal(t[0][i],i)
    assert.equal(t[i][0],i)
    assert.deepEqual([...new Set(t[i])].sort((a,b)=>a-b),elems)
    for (const j of elems) for (const k of elems)
      if (t[i][t[j][k]]!==t[t[i][j]][k]) throw Error('associativity')
  }
  return t
}
function checkP(p,size,id,mul,x,y,sq,last,centralX) {
  const rx=new Int32Array(2*p+1), ry=new Int32Array(2*p+1)
  let cx=0
  for(let g=0;g<size;g++) {
    if(mul(x,g)===mul(g,x)) cx++
    assert.equal(mul(y,g),mul(g,y))
    let u=id
    for(let j=1;j<=2*p;j++){
      u=mul(u,g)
      if(u===x) rx[j]++
      if(u===y) ry[j]++
    }
  }
  assert.equal(size/cx,centralX)
  assert.deepEqual([rx[2],ry[2]],[sq,sq])
  for(let j=1;j<2*p;j++) if(sf(j)) assert.equal(rx[j],ry[j])
  assert.deepEqual([rx[2*p],ry[2*p]],last)
  assert.ok(last[0]<last[1])
  return 'G='+size+'  class='+size/cx+'  r2='+sq+'  final='+last
}
// Build both coset spaces in (25). For each exponent through p, compare
// the actual multiplicities in permutation classes using disjoint cycles.
function checkAction(p,size,mul,x,y,c,e) {
  const w=mul(c,y), W=[0]
  while(mul(W.at(-1),w)!==0) {
    W.push(mul(W.at(-1),w))
    assert.ok(W.length<=2*p)
  }
  assert.equal(W.length,2*p)
  assert.ok(!W.includes(x))
  const act=K=>{
    const reps=[], owner=new Int32Array(size).fill(-1)
    for(let g=0;g<size;g++) if(owner[g]===-1) {
      for(const k of K) {
        const i=mul(g,k)
        assert.equal(owner[i],-1)
        owner[i]=reps.length
      }
      reps.push(g)
    }
    assert.equal(reps.length*K.length,size)
    return (g,hist,weight)=>{
      const seen=new Uint8Array(reps.length)
      for(let i=0;i<reps.length;i++) if(!seen[i]) {
        let j=i, len=0
        while(!seen[j]) {
          seen[j]=1
          j=owner[mul(g,reps[j])]
          len++
        }
        assert.equal(i,j)
        hist[len]=(hist[len]||0)+weight
      }
    }
  }
  const first=act(W), second=act([0,x])
  const a=(1+e)*size/2
  const types=range(p+1).map(()=>new Map())
  const type=g=>{
    const hist={}
    first(g,hist,p)
    second(g,hist,e)
    assert.equal(Object.entries(hist).reduce((s,[j,v])=>s+(+j)*v,0),a)
    return JSON.stringify(hist)
  }
  for(let g=0;g<size;g++) {
    let u=0, code
    for(let j=1;j<=p;j++){
      u=mul(u,g)
      if(sf(j)&&(u===x||u===y)) {
        code??=type(g)
        const t=types[j]
        t.set(code,(t.get(code)||0)+(u===x?1:-1))
      }
    }
  }
  for(let j=1;j<p;j++) for(const v of types[j].values()) assert.equal(v,0)
  assert.ok(types[p].get(type(w))<0)
  const b=BigInt(a), C=36n*b**4n
  const roots=[...range(a-3).map(i=>6n*BigInt(i+1)),6n*(b-2n)+2n]
  assert.ok(roots.every((r,i)=>i===0||r-roots[i-1]>=6n))
  assert.ok(roots.reduce((s,r)=>s+r*r,0n)<2n*C)
  assert.equal(C%36n,0n)
  assert.ok(roots.every(r=>r%2n===0n))
  assert.ok(roots.slice(0,-1).every(r=>r%3n===0n))
  assert.equal(roots.at(-1)%3n,2n)
  console.log('permutation classes checked through',p,'at degree',a)
}
function checkSpecial(p) {
  // Write a normal form using four or three digits in the indicated bases.
  const bases=p===11?[8,4,2,2]:[32,2,2]
  function pack(d) {
    let a=0
    for(let i=bases.length-1;i>=0;i--) a=a*bases[i]+mod(d[i],bases[i])
    return a
  }
  const words=range(128).map(t=>bases.map(b=>{
    const x=t%b
    t=Math.floor(t/b)
    return x
  }))
  const n=table(128,(u,v)=>{
    const [i,j,k,l]=words[u], [I,J,K,L]=words[v]
    if(p===11) {
      const s=j+(l?3:1)*J
      const r=i+(k?3:1)*I+4*(j*I+k*K+l*L+Math.floor(s/4))
      return pack([r,s,k+K,l+L])
    }
    let w=I
    if(k) w=17*w+16*J
    if(j) w=15*w
    return pack([i+w,j+J,k+K])
  })
  const x=p===11?pack([0,0,1,1]):pack([0,0,1])
  const y=p===11?4:16
  const images=p===11?[[0,1,0,0],[3,0,0,0],[0,0,0,1],[0,0,1,0]]
                      :[[25,0,1],[8,1,0],[0,0,1]]
  const alpha=words.map(d=>d.reduce((u,e,k)=>{
    for(let i=0;i<e;i++) u=n[u][pack(images[k])]
    return u
  },0))
  assert.equal(new Set(alpha).size,128)
  for(const z of [x,y]) {
    assert.equal(n[z][z],0)
    assert.equal(alpha[z],z)
  }
  for (const u of range(128)){
    assert.equal(alpha[alpha[u]],n[n[x][u]][x])
    for(const v of range(128)) assert.equal(alpha[n[u][v]],n[alpha[u]][alpha[v]])
    // Compare the collected formulas in the paper point by point.
    const [i,j,k,l]=words[u]
    if(p===11) {
      const r=i+3**(k+1)*j+4*(i*j+j*j), s=j+3**l*i
      assert.equal(n[u][alpha[u]],pack([r+4*Math.floor(s/4),s,k+l,k+l]))
    } else {
      const c=15**j*17**k
      const r=i+c*(25*i+8*i*(i-1)+8*j+16*i*j)+16*k*j
      assert.equal(n[u][alpha[u]],pack([r,0,i]))
      assert.equal(n[u][u],pack([(1+c)*i+16*k*j,0,0]))
    }
  }
  const h=table(256,(a,b)=>{
    const v=b%128, w=n[a%128][a>=128?alpha[v]:v]
    return (a>=128 && b>=128?n[w][x]:w)+((a^b)&128)
  })
  const ct=range(4).map(()=>0)
  for(let i=0;i<256;i++) for(const [j,z] of [x,y].entries())
    if(h[i][i]===z) ct[2*(i>>7)+j]++
  assert.deepEqual(ct,[0,4*p,4,0])
  const mul=(u,v)=>256*mod((u>>8)+(u&128?-1:1)*(v>>8),p)+h[u%256][v%256]
  checkAction(p,256*p,mul,x,y,256,p===11?8:2)
  const msg=checkP(p,256*p,0,mul,x,y,4*p,[4*p,4*p*p],p===11?8:2)
  console.log(p,msg,'A,B='+ct)
}
for(const p of [11,13]) checkSpecial(p)

// Independent products in each quaternion group and the plus family.
// Cyclic padding acts on a generator, so contributes 0 or 1 for each test.
function checkFamily(p,plus,R) {
  const h=p+(plus?1:-1), M=2*h, size=16*p*h
  let mul,x,y
  if (plus) {
    const pack=(k,i,j,e)=>mod(k,p)+p*(mod(i,M)+M*(mod(j,4)+4*mod(e,2)))
    const words=range(size).map(u=>[u%p,Math.floor(u/p)%M,Math.floor(u/(p*M))%4,Math.floor(u/(4*p*M))])
    mul=(u,v)=>{
      const [k,i,j,e]=words[u], [K,I,J,E]=words[v]
      return pack(k+(e?-K:K),i+(j%2?-I:I),j+(e?-J:J),e+E)
    }
    x=pack(0,h,0,0)
    y=pack(0,0,2,0)
  } else {
    const q=(m,u,v)=>mod(u%(2*m)+(u>=2*m?-1:1)*(v%(2*m))+(u>=2*m&&v>=2*m?m:0),2*m)
      +2*m*((u>=2*m)^(v>=2*m))
    mul=(u,v)=>q(p,u%(4*p),v%(4*p))+4*p*q(h,Math.floor(u/(4*p)),Math.floor(v/(4*p)))
    x=p
    y=4*p*h
  }
  if(R===1) checkAction(p,size,mul,x,y,plus?1:2,1)
  const rx=new Int32Array(2*p+1),ry=new Int32Array(2*p+1)
  for(let g=0;g<size;g++){
    assert.equal(mul(x,g),mul(g,x))
    assert.equal(mul(y,g),mul(g,y))
    let w=0
    for(let j=1;j<=2*p;j++){
      w=mul(w,g)
      if(w===x) rx[j]++
      if(w===y) ry[j]++
    }
  }
  assert.deepEqual([rx[2],ry[2]],plus?[4*h,4*h]:[4*p,4*p])
  assert.deepEqual([rx[2*p],ry[2*p]],plus?[8*p,4*p*h]:[4*p,4*p*p])
  for(let j=1;j<=2*p;j++) if(sf(j)) {
    const c=range(R).filter(t=>(t*j)%R===1%R).length
    if(j<2*p) assert.equal(rx[j]*c,ry[j]*c)
    else assert.equal(c,1)
  }
}
for(const [p,minus,plus] of [[3,1,1],[5,1,3],[7,3,1],[11,5,3],[13,3,7],[17,1,3],[31,15,1]]) {
  checkFamily(p,false,minus)
  checkFamily(p,true,plus)
}
console.log('14 family checks passed')

// Direct arithmetic checks on the rows in the text.
const primes=[3,5,7,11,13,17,19,23,29]
for(const [p,a,b,best] of [[7,2016,50400,2016],[11,8800,8096,8096],[13,7488,33696,7488],[31,223200,1312416,223200]]) {
  const cost=m=>16*m*(m-1)*primes.filter(q=>q<p&&m*(m-1)%q===0).reduce((x,y)=>x*y,1)
  assert.equal(cost(p),a)
  assert.equal(cost(2*p+1),b)
  let min=Infinity
  for(let m=3;16*m*(m-1)<=best;m+=2) if(m*(m-1)%p===0) min=Math.min(min,cost(m))
  assert.equal(min,best)
}
console.log('comparison rows passed')
