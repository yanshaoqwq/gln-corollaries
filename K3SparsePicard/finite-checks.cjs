'use strict'
// Run with Node.js 22 or later. No dependencies and no network access.
// All finite product and Fourier checks use integers. Only the last part uses quadrature.
const assert = require('node:assert/strict')
const range = n => Array.from({length:n}, (_,i) => i)
const prod = x => x.reduce((a,b) => a*BigInt(b),1n)
const abs = x => x < 0n ? -x : x
const perms = a => a.length ? a.flatMap((v,i) =>
  perms(a.filter((_,j) => j!==i)).map(p => [v,...p])) : [[]]
function* sorted(k,max,min=0) {
  if(!k){yield [];return}
  for(let j=min;j<=max;j++)for(const tail of sorted(k-1,max,j))yield [j,...tail]
}
function roots(t){
  const L=t.slice()
  for(let i=0;i<t.length;i++)for(let j=i+1;j<t.length;j++)L.push(t[i]-t[j],t[i]+t[j])
  return L
}
function phi(m){
  let n=m,out=m
  for(let p=2;p<=n;p++)if(n%p===0){out-=out/p;while(n%p===0)n/=p}
  return out
}
for(let r=1;r<=10;r++){
  const n=2*r+1, orders=range(2*n*n).map(i=>1+i).filter(i=>phi(i)<=n)
  assert(orders.includes(n))
  for(let m=1;m<=10000;m++)assert(2*phi(m)**2>=m)
  assert.deepEqual(orders.filter(m=>phi(m)<=2),[1,2,3,4,6])
  const t=range(r).map(i=>i+1)
  assert(roots(t).every(a=>a%n!==0))
  if(r===10)console.log('SO(21) possible orders by degree alone ('+orders.length+')',orders.join(','))
}
let gapCount=0, sharp=0
for(let r=1;r<=10;r++)for(let k=1;k<=r;k++){
  const active=range(r).map(i=>i<k?1:0)
  const touch=active.reduce((a,x)=>a+active.filter(y=>x||y).length,0)
  assert.equal(touch,k*(2*r-k))
  for(const z of sorted(k,9)){
    const h=z.map((x,i)=>1+x-(z[i-1]||0))
    const P=prod(roots(z).map(x=>1+Math.abs(x)))*prod(z.map(x=>1+x))**BigInt(2*(r-k))
    const lo=prod(h)**BigInt(2*r-k)*BigInt(Math.max(...h))
    const hi=P*BigInt(Math.min(...h))
    assert(hi>=lo); if(hi===lo)sharp++
    gapCount++
  }
}
console.log('Sorted gap profiles',gapCount,'equalities in (10)',sharp)
function parity(p){
  let d=1n
  p.forEach((x,i)=>p.slice(i+1).forEach(y=>{if(x>y)d=-d}))
  return d
}
function weyl(r){
  const permutations=perms(range(r)), a=range(r).map(i=>2*(r-i)-1)
  const W=permutations.flatMap(p=>range(2**r).map(mask=>{
    const sign=range(r).map(i=>mask>>i&1?-1:1)
    return {apply:t=>p.map((v,i)=>sign[i]*t[v]),det:parity(p)*prod(sign)}
  }))
  const den=prod(roots(a))
  function dim(v){
    const num=prod(roots(v))
    assert(num>0n && num%den===0n)
    return num/den
  }
  return {permutations,W,a,dim}
}
function add(map,k,x){
  if(!x)return
  const v=(map.get(k)||0n)+x
  if(v)map.set(k,v);else map.delete(k)
}
function convolve(a,b){
  const out=new Map()
  for(const [x,u] of a)for(const [y,v] of b)add(out,x+y,u*v)
  return out
}
function power(D,M){
  const f=new Map(range(2*D-1).map(i=>[i-D+1,BigInt(D-Math.abs(i-D+1))]))
  let K=new Map([[0,1n]])
  for(let j=0;j<M;j++)K=convolve(K,f)
  return K
}
let cases=0, dominantCount=0
for(let r=1;r<=3;r++){
  const {permutations,W,a,dim}=weyl(r)
  // Centers use units pi/2. Sign averaging sends a phase to an integer cosine.
  for(const s of [[0],[1],[2],[0,0],[0,1],[1,1],[1,2],[2,2]]){
    const k=s.length
    if(k>r)continue
    const z=roots(s).map(x=>x%4===0)
    const b=z.filter(Boolean).length,M=Math.max(1,b)
    const cost=prod(z.map((v,i)=>v?(i<k?2:4):1))
    for(const D of [2,3,5,8]){
      const K=power(D,M), f=new Map(), F=new Map()
      const scale=BigInt(permutations.length)*BigInt(D)**BigInt(2*M*k)
      for(const p of permutations){
        const m=Array(r).fill(0)
        function visit(i,c){
          if(i===k){add(f,m.join(','),c);return}
          for(const [j,v] of K){
            const phase=[1n,0n,-1n,0n][Math.abs(j*s[i])%4]
            if(phase){m[p[i]]=j;visit(i+1,c*v*phase)}
          }
        }
        visit(0,1n)
      }
      // Store doubled frequencies of f Delta and recover all dominant coefficients.
      for(const [key,c] of f){
        const m=key.split(',').map(Number)
        assert(m.filter(Boolean).length<=k)
        for(const w of W)add(F,w.apply(a).map((x,i)=>x+2*m[i]).join(','),w.det*c)
      }
      let val=0n, mass=0n, norm=0n, cells=0
      for(const [key,c] of F){
        norm+=abs(c)
        const v=key.split(',').map(Number)
        if(!v.every((x,i)=>x>0 && (!i||v[i-1]>x)))continue
        assert(v.slice(k).every(x=>x<=2*r-1))
        assert(v[0]<=a[0]+2*M*(D-1))
        for(const w of W)assert.equal(F.get(w.apply(v).join(',')),c*w.det)
        if(key===a.join(','))mass=c
        val+=c*dim(v); cells++
      }
      assert(mass>0n && mass<=scale)
      assert.equal(cells*W.length,F.size)
      assert.equal(val,[...f.values()].reduce((x,y)=>x+y,0n))
      // The factors of Delta away from the vanishing subsystem each cost at most two.
      assert(norm*BigInt(D)**BigInt(b)<=scale*2n**BigInt(r*r-b)*cost)
      dominantCount+=cells;cases++
    }
  }
}
console.log('Weyl polynomials',cases,'dominant coefficients',dominantCount)
// Check the marginal frequency restriction, derivative cancellation, and
// B_lambda(0)=0 used for the uniform crossing estimate.
let characters=0, modes=0
for(let r=1;r<=4;r++){
  const {W,a}=weyl(r)
  const byTail=new Map()
  for(const w of W){
    const [x,...tail]=w.apply(a), key=tail.join(',')
    if(!byTail.has(key))byTail.set(key,[])
    byTail.get(key).push([x,w.det])
  }
  for(const z of sorted(r,7)){
    const v=a.map((x,i)=>x+2*z[r-1-i]), top=z[r-1], B=new Map()
    for(const w of W){
      const [x,...tail]=w.apply(v)
      for(const [y,d] of (byTail.get(tail.join(','))||[])){
        const m=(x-y)/2
        assert(Number.isInteger(m))
        assert(Math.abs(Math.abs(m)-top)<=2*r)
        add(B,m,d*w.det)
      }
    }
    let value=0n,d2=0n
    for(const [m,c] of B){
      assert.equal(c,B.get(-m))
      value+=c;d2-=BigInt(m*m)*c;modes++
    }
    assert.equal(value,0n)
    // A and Delta are both odd. The two mixed terms account for all of d2.
    assert(abs(d2)<=BigInt(2*W.length*W.length*(top+r)*r))
    if(top===0)assert(d2>0n)
    characters++
  }
}
console.log('Marginal character tests',characters,'nonzero frequencies',modes)
const pi=Math.PI

function deltaSq(t){
  let out=1
  for(let i=0;i<t.length;i++)out*=4*Math.sin(t[i]/2)**2
  for(let i=0;i<t.length;i++)for(let j=i+1;j<t.length;j++){
    out*=4*Math.sin((t[i]-t[j])/2)**2
    out*=4*Math.sin((t[i]+t[j])/2)**2
  }
  return out
}
function marginalTwo(r,s,n=4096){
  assert.equal(r,2)
  let total=0
  for(let i=0;i<n;i++)total+=deltaSq([s,2*pi*(i+.5)/n])
  return total/n
}
function factorial(n){let out=1;for(let i=2;i<=n;i++)out*=i;return out}
function closedSingle(r,s){
  const S=range(r).reduce((a,j)=>a+Math.sin((j+.5)*s)**2,0)
  if(Math.abs(s)<1e-12)return r*(4*r*r-1)/(18*pi)
  if(Math.abs(s-pi)<1e-12)return 2*r/pi
  return 4*S/pi
}
function numericalSingle(r,s){
  const W=2**r*factorial(r), planes=Math.abs(Math.sin(s))<1e-12?r:2*r
  const I=r===1?deltaSq([s]):marginalTwo(r,s)
  return planes/(W*2*pi)*2*I
}
for(const s of [pi/7,pi/3,pi/2,pi,5*pi/3]){
  const exact=closedSingle(2,s), numerical=numericalSingle(2,s)
  assert(Math.abs(exact-numerical)<1e-10,'single-angle constant mismatch')
}
const eps=1e-5, r0=2, W0=2**r0*factorial(r0)
const derivative=marginalTwo(r0,eps)/eps**2
const zeroNumerical=r0/(W0*2*pi)*derivative*2/3
assert(Math.abs(zeroNumerical-closedSingle(r0,0))<1e-8)
console.log('Single-angle constants closed form verified')
function sineKernel(r,x,y){
  let out=0
  for(let j=0;j<r;j++)out+=4*Math.sin((j+.5)*x)*Math.sin((j+.5)*y)
  return out
}
const regular=[pi/3,2*pi/3]
const det2=sineKernel(2,regular[0],regular[0])*sineKernel(2,regular[1],regular[1])-
  sineKernel(2,regular[0],regular[1])**2
assert(Math.abs(det2/pi**2-12/pi**2)<1e-12)
console.log('Regular sine-kernel constant verified')
// Quadrature on SO(3) against (1-cos t)/2pi. Work on [0,pi] with
// both signs counted, including merged arcs at the endpoints.
function mass(s,R){
  const l=Math.max(0,s-R), h=Math.min(pi,s+R), n=1000
  let sum=0
  for(let i=0;i<n;i++)sum+=2*Math.sin((l+(i+.5)*(h-l)/n)/2)**2
  return sum*(h-l)/(pi*n)
}
const R=.001
for(const [s,c,p] of [[0,1/(6*pi),3],[pi,2/pi,1],[pi/2,2/pi,1],[pi/3,1/pi,1]]){
  assert(Math.abs(mass(s,R)/(c*R**p)-1)<1e-6)
}
let min=Infinity,max=0
for(const rad of [.1,.01,.001,.0001]){
  for(const x of [0,.02,.25,.5,.99,1,1.1,2,5,10]){
    for(const s of [rad*x,pi-rad*x]){
      const ratio=mass(s,rad)/(rad*(rad+2*Math.sin(s/2))**2)
      min=Math.min(min,ratio);max=Math.max(max,ratio)
      assert(ratio>.04 && ratio<.5)
    }
  }
}
console.log('SO(3) fixed constants verified by quadrature. Moving ratios',min.toFixed(6),max.toFixed(6))
// SO(5), two prescribed angles. Partition the folded square by all
// endpoints, then integrate each accepted cell once with Gauss-Legendre.
// These checks include simultaneous short, sum and difference walls.
const g=t=>4*Math.sin(t/2)**2
const absc=[.1834346424956498,.525532409916329,.7966664774136267,.9602898564975363]
const weight=[.362683783378362,.3137066458778873,.2223810344533745,.1012285362903763]
function cellNodes(l,h){
  const m=(l+h)/2,d=(h-l)/2
  return absc.flatMap((t,i)=>[[m+t*d,d*weight[i]],[m-t*d,d*weight[i]]])
}
function twoMass([s,t],rad){
  const p=[...new Set([0,pi,s-rad,s+rad,t-rad,t+rad].filter(x=>x>=0&&x<=pi))].sort((x,y)=>x-y)
  let total=0
  for(let i=1;i<p.length;i++)for(let j=1;j<p.length;j++){
    const a=(p[i-1]+p[i])/2,b=(p[j-1]+p[j])/2
    const test=(u,v)=>Math.abs(a-u)<=rad&&Math.abs(b-v)<=rad
    if(!test(s,t)&&!test(t,s))continue
    for(const [x,wx] of cellNodes(p[i-1],p[i]))
      for(const [y,wy] of cellNodes(p[j-1],p[j]))
        total+=wx*wy*g(x)*g(y)*g(x-y)*g(x+y)
  }
  return total/(8*pi*pi)
}
const fixed=[[[0,0],1/525,10],[[pi,pi],16/45,6],[[0,pi],16/3,4],
             [[pi/2,pi/2],16/3,4],[[pi/3,2*pi/3],12,2]]
let maxRelative=0
for(const [s,c,p] of fixed){
  const error=Math.abs(twoMass(s,R)/(c*R**p/pi**2)-1)
  maxRelative=Math.max(maxRelative,error)
  assert(error<4e-6,JSON.stringify({s,c,p,error}))
}
let qmin=Infinity,qmax=0,nTests=0
for(const rad of [.01,.001,.0001])for(const t of [0,.25,.9,1,1.5,1.99,2,2.01,3,10]){
  for(const s of [[0,t*rad],[pi-t*rad,pi],[pi/2,pi/2+t*rad],[rad,t*rad]]){
    const Q=roots(s).reduce((v,a)=>v*(rad+Math.sqrt(g(a))),1)
    const ratio=twoMass(s,rad)/(rad**2*Q**2)
    assert(ratio>1e-6 && ratio<.2)
    qmin=Math.min(qmin,ratio);qmax=Math.max(qmax,ratio); nTests++
  }
}
console.log('SO(5) fixed centers',fixed.length,'max relative deviation at R=0.001',maxRelative.toExponential(5))
console.log('SO(5) collision cases',nTests,'moving ratios',qmin.toFixed(8),qmax.toFixed(8))
// Evaluate (8c) from the derivative rows and the moment determinants.
// These checks also catch an incorrect doubling at the inversion-fixed endpoint.
function determinant(A) {
  if(!A.length)return 1
  return A[0].reduce((s,x,j)=>s+(-1)**j*x*determinant(A.slice(1).map(row=>row.filter((_,i)=>i!==j))),0)
}
function confluent(r,centers){
  const J=[]
  let moments=1,b=0
  for(const c of new Set(centers)){
    const orders=range(centers.filter(t=>t===c).length).map(a=>c===0?2*a+1:c===pi?2*a:a)
    for(const l of orders){
      b+=l
      J.push(range(r).map(j=>2*((c===pi?-1:1)*(j+.5))**l*
        Math.sin((j+.5)*c+l*pi/2)/factorial(l)))
    }
    moments*=determinant(orders.map(l=>orders.map(h=>
      (c===0||c===pi?1:1+(-1)**(l+h))/(l+h+1))))
  }
  const gram=J.map(x=>J.map(y=>x.reduce((s,v,i)=>s+v*y[i],0)))
  return [determinant(gram)*moments/(2*pi)**centers.length,centers.length+2*b]
}
for(const [s,c,p] of fixed){
  const [value,exponent]=confluent(2,s)
  assert.equal(exponent,p)
  assert(Math.abs(value*pi**2-c)<1e-11)
}
for(const [s,c] of [[0,665/3],[pi/3,19],[pi/2,20],[2*pi/3,21],[pi,20]]){
  const [value,exponent]=confluent(10,[s])
  assert.equal(exponent,s===0?3:1)
  assert(Math.abs(value*pi-c)<1e-11 && Math.abs(closedSingle(10,s)*pi-c)<1e-11)
}
// Independent rank-three check via a product of Weyl root factors, with
// an extra free variable integrated on the whole folded interval when k=2.
// The quadrature on a full period integrates the trigonometric polynomial.
function threeLeading(s){
  const rad=.0001, k=s.length
  const intervals=s.map(c=>cellNodes(Math.max(0,c-rad),Math.min(pi,c+rad)))
  if(k===2)intervals.push(range(16).map(i=>[pi*(i+.5)/16,pi/16]))
  let sum=0
  for(const [x,wx] of intervals[0])for(const [y,wy] of intervals[1])for(const [z,wz] of intervals[2])
    sum+=wx*wy*wz*deltaSq([x,y,z])
  const mult=[...new Set(s)].reduce((d,c)=>d*factorial(s.filter(t=>t===c).length),1)
  const [value,p]=confluent(3,s)
  return Math.abs(sum/(mult*(2*pi)**3*value*rad**p)-1)
}
const rank3=[[0,0],[pi,pi],[pi/3,pi],[pi/4,pi/4],[0,pi/2,pi],
  [0,0,0],[pi,pi,pi],[pi/3,pi/3,pi/3],[0,pi/2,pi/2],[pi/3,pi/2,pi]]
const error3=Math.max(...rank3.map(threeLeading))
assert(error3<2e-6,'rank-three error '+error3)
let overlapError=0
for(const z of [0,.25,.9,1,1.99,2,2.01,3,10]){
  // At pi/2 the leading Weyl density on the folded square is
  // 16 (u-v)^2 R^2 / (8 pi^2), with two copies of the ordered region.
  const P=4*z*z+8/3-Math.max(0,2-z)**4/12
  let previous
  for(const rad of [.0004,.0002,.0001]){
    const actual=twoMass([pi/2,pi/2+rad*z],rad)
    const ratio=actual/(4*P*rad**4/pi**2)
    // Reflection about z/2 makes the average of u+v exactly z.
    const remainder=Math.abs(ratio-1-z*rad)
    assert(remainder<60*rad**2,'quadratic remainder '+JSON.stringify({z,rad,remainder}))
    if(previous!==undefined)assert(remainder<=.27*previous+2e-10)
    previous=remainder
    if(rad===.0001)overlapError=Math.max(overlapError,remainder)
  }
}
assert(overlapError<3e-6,'overlap error '+overlapError)
console.log('Confluent constants: 5 quartic, 5 SO(5), 10 SO(7). Max SO(7) relative error',error3.toExponential(4))
console.log('Two moving targets: 27 checks. Max corrected relative error at R=0.0001',overlapError.toExponential(4))
console.log('All finite checks passed.')
