// Deterministic cross-checks for PoissonRelations.md. No packages required.
'use strict'
const assert=require('node:assert/strict')
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a)
const norm=m=>Math.max(...m.map(Math.abs))
const sum=a=>a.reduce((t,x)=>t+x,0)
const phi=n=>sum(Array.from({length:n},(_,i)=>Number(gcd(i,n)===1)))
function* cube(r,V,p=[]) {
  if(!r){if(p.find(x=>x!==0)>0)yield p; return}
  for(let x=-V;x<=V;x++)yield* cube(r-1,V,[...p,x])
}
function close(a,b) {assert(Math.abs(a-b)<1e-10*(1+Math.abs(b)), a+' vs '+b)}
let cases=0, hits=0, exact=0, thresholds=0, parallel=0, parallelHits=0, nontrivial=0
const configs=[
  [1,[1,2,5,9,17,32,63,95],801],[1,[69],351],
  [2,[1,3,4,7,11],43],[2,[3,8,12],39],[2,[7],36],
  [3,[1,2,5],15],[3,[2,4],13],[3,[3],14]
]
// z=1/9. Scan each scheduled height, with integer comparisons even at ties.
// Independently count through primitive pairs and predicted clusters.
for(const [r,S,Q] of configs){
  const V=S.at(-1), U=S[0]
  const radius=h=>S.find(x=>x>=h)
  const rows=Array.from(cube(r,V),m=>{
    const h=norm(m),d=m.reduce(gcd,0),H=radius(h)
    return {m,h,d,H,weight:2*phi(d)/d}
  })
  const signed=x=>sum(rows.filter(t=>t.h<=x+1e-12).map(t=>t.weight))
  const A=1+sum(S.slice(1).map((b,i)=>1-(S[i]/b)**r))
  close(A,sum(S.map((H,i)=>(H**r-(i?S[i-1]**r:0))/H**r)))
  for(let k=1;k<=V+1;k++){
    const n=h=>signed(h/k)
    const moments=S.map((H,i)=>(n(H)-(i?n(S[i-1]):0))/H**r)
    const cutoff=sum(rows.filter(t=>t.h*k<=V).map(t=>t.weight/radius(t.h*k)**r))
    const byLayer=n(V)/V**r + sum(S.slice(1).map((b,i)=>n(S[i])*(1/S[i]**r-1/b**r)))
    close(cutoff/(9*k),byLayer/(9*k))
    close(cutoff/(9*k),sum(moments)/(9*k))
    thresholds++
  }
  for(let c=0;c<Q**r;c++) {
    const t=Array.from({length:r},(_,j)=>Math.floor(c/Q**j)%Q)
    let raw=0,prim=0,multiples=0
    const actual=new Map(),predicted=new Map()
    for(const {m,h,d,H} of rows) {
      const dot=sum(t.map((a,j)=>a*m[j]))
      const n=Math.round(dot/Q), err=Math.abs(dot-Q*n)
      const first=S.find(x=>x>=h && err*9*x**r<=Q)
      if(first===undefined)continue
      assert.equal(first,H)
      actual.set(m.join(','),[n+0,H])
      if(err===0)exact++
      raw++
      if(gcd(d,n)!==1)continue
      prim++
      for(let k=1;h*k<=V;k++){
        const Hk=radius(h*k)
        if(err*9*k*Hk**r>Q)break
        const id=m.map(a=>a*k).join(',')
        assert(!predicted.has(id))
        predicted.set(id,[n*k+0,Hk])
        multiples++
      }
    }
    assert.equal(raw,multiples)
    assert.equal(prim===0,raw===0)
    assert.deepEqual(actual,predicted)
    if(raw>prim)nontrivial++
    hits+=raw; cases++
  }
}
// Count overlaps directly, including wraparound. T is scaled by 1/(9u)
// here, so qualifying pairs can be checked by integer arithmetic.
for(let a=1;a<=41;a++)for(let b=a+1;b<=85;b++)for(const [u,v] of [[1,1],[2,5],[3,25],[a,b]]){
  const D=9*u*v, num=b*v+a*u
  let eligible=0, mass=0
  for(let j=0;j<a;j++)if(gcd(j,a)===1)
    for(let k=0;k<b;k++)if(gcd(k,b)===1){
      const d=Math.abs(b*j-a*k), delta=Math.min(d,a*b-d)
      assert(delta>0)
      if(D*delta>num)continue
      eligible++
      mass+=Math.min(2*a*u,num-D*delta)
    }
  assert(eligible*D<=2*num)
  // Each length is in units 1/(abD), the upper bound is 8/(81uv).
  assert(9*mass<=8*a*b)
  parallel++
  if(mass>0)parallelHits++
}
assert(nontrivial>0 && exact>0 && parallelHits>0)
console.log({cases,hits,nontrivial,exact,thresholds,parallel,parallelHits})

// Low Fourier energy of a selected set, checked by integrating arcs.
// For r=2 group by primitive line. For r=1 compare Ramanujan inversion.
function mobius(d){
  let s=1
  for(let p=2;p*p<=d;p++)if(d%p===0){
    d/=p; s=-s
    if(d%p===0)return 0
  }
  return d===1?s:-s
}
let ramChecks=0, energyChecks=0
for(let d=1;d<=75;d++)for(let k=1;k<=125;k++){
  let x=0,y=0,c=0
  for(let j=0;j<d;j++)if(gcd(j,d)===1){
    x+=Math.cos(2*Math.PI*k*j/d)
    y+=Math.sin(2*Math.PI*k*j/d)
  }
  for(let e=1;e<=d;e++)if(d%e===0&&k%e===0)c+=e*mobius(d/e)
  close(x,c);close(y,0);ramChecks++
}
for(const H of [4,9,15])for(const Z of [1,2,4,10])for(const T of [1,8,29,100]){
  const lines=new Map()
  for(const m of cube(2,H)){
    const h=norm(m),d=m.reduce(gcd,0)
    if(h<=H/2||d>Z)continue
    const key=m.map(x=>x/d).join(',')
    if(!lines.has(key))lines.set(key,{length:h/d,arcs:[]})
    for(let j=0;j<d;j++)if(gcd(j,d)===1&&(j+Math.abs(m[1]))%3!==1)
      lines.get(key).arcs.push([j/d,1/(9*h*h*d)])
  }
  let energy=0
  for(const {length,arcs} of lines.values())for(let k=1;k*length<=T;k++){
    let x=0,y=0
    for(const [j,w] of arcs){
      const mass=Math.sin(2*Math.PI*k*w)/(Math.PI*k)
      x+=mass*Math.cos(2*Math.PI*k*j)
      y+=mass*Math.sin(2*Math.PI*k*j)
    }
    energy+=2*(x*x+y*y)
  }
  const cap=lines.size*(4*T*Z/H)*(8*Z/(9*H*H))**2
  assert(energy<=cap+1e-12);energyChecks++
}
console.log({ramChecks,energyChecks})

// A reproducible rank-one check reaching large heights. At z<1/2,
// Legendre's criterion restricts primitive hits to convergents.
// Cross-check this shortcut by direct counting at small heights.
let seed=0x42fabcda
function draw(){
  seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5
  return BigInt(seed>>>0)
}
function sample(bits,nsamples,ztest){
  const V=1n<<BigInt(bits), D=1n<<BigInt(2*bits+64)
  const z=BigInt(ztest),lambda=12/Math.PI**2*(1+Math.log(Number(V)))/ztest
  let prim=0,multi=0,zero=0,raw=0
  for(let i=0;i<nsamples;i++){
    let a=0n
    for(let j=0;j<2*bits+64;j+=32)a=(a<<32n)+draw()
    a%=D
    // Euclidean remainders give |q a-pD| for successive convergents.
    let A=a,B=D,x=1n,y=0n,P=0,R=0
    while(B>0n){
      const q=x+(A/B)*y
      if(q>V)break
      const rem=A%B
      if(q*rem*z<=D){
        P++
        let k=1n,hi=V/q
        while(k<hi){
          let mid=(k+hi+1n)/2n
          if(mid*mid*q*rem*z<=D)k=mid
          else hi=mid-1n
        }
        R+=Number(k)
      }
      A=B;B=rem;x=y;y=q
    }
    if(bits<=8){
      let p=0,r=0
      for(let q=1n;q<=V;q++){
        const n=(q*a+D/2n)/D
        let err=q*a-n*D
        if(err<0n)err=-err
        if(q*err*z<=D){r++;if(gcd(Number(q),Number(n))===1)p++}
      }
      assert.equal(P,p);assert.equal(R,r)
    }
    prim+=P; raw+=R;zero+=Number(P===0);multi+=Number(P<R)
  }
  console.log('rank one log2(V) =',bits,'samples =',nsamples,'z = 1/'+ztest,
    'observed and model [mean primitive, P(empty), P(repetition), mean raw]',
    [prim/nsamples,zero/nsamples,multi/nsamples,raw/nsamples].map(x=>x.toFixed(5)).join(' '),
    [lambda,Math.exp(-lambda),1-Math.exp(-lambda/4),lambda*Math.PI**2/6].map(x=>x.toFixed(5)).join(' '))
}
sample(8,1200,9)
sample(64,6000,55)
sample(256,6000,217)
