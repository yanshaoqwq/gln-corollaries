// Critical recurrence error. All upper estimates are rounded up on scale H.
// Compute the initial segment of the mass DOWNWARD and charge any remainder at 1.
'use strict'
const assert = require('node:assert/strict')
const data = require('node:fs').readFileSync('blocks.bin')
const H = 10n**24n
const ceil = (x,y) => (x+y-1n)/y
const max = (a,b) => a>b?a:b
const min = (a,b) => a<b?a:b
let at=0
function read(){ const n=data.readInt32LE(at); at+=4; return n }
const J=read(), B=read()
assert(J===29 && B===8192)
const b=[]
for(let i=0;i<J;i++){
  const n=BigInt(read()), d=BigInt(read())
  assert(0n<=n && (1n<<BigInt(i))<=d && d<(2n<<BigInt(i)))
  b.push(ceil(H*n,d))
  at+=8*B
}
assert(at===data.length)
const P=2**19
const nonprime=new Uint8Array(P+1), primes=[]
let E=H
for(let p=3;p<=P;p+=2) if(!nonprime[p]){
  for(let f=p*p;f<=P;f+=2*p) nonprime[f]=1
  const v=BigInt(p), w=v**3n
  primes.push(v)
  E=ceil(E*w,w-3n*v-2n)
}
E=ceil(E*BigInt(P),BigInt(P-4))
assert(E<=2305538n*H/1000000n)
const A=46, N=1n<<BigInt(A), mass=Array(A+1).fill(0n)
function enumerate(pos,d,c){
  // Every d>1 is odd, so the bit length is ceil(log_2 d).
  const k=d===1n?0:d.toString(2).length
  mass[k]+=H*c/d
  for(let j=pos;j<primes.length;j++){
    const p=primes[j]
    let x=d*p*p
    if(x>N)break
    let t=3n, u=0n,v=1n
    while(x<=N){
      enumerate(j+1,x,c*t)
      ;[t,u,v]=[3n*u+2n*v,t,u]
      x*=p
    }
  }
}
enumerate(0,1n,1n)
const residual=E-mass.reduce((x,y)=>x+y)
assert(residual>=0n)
const R=10n**9n
const u=840896416n, v=707106782n, w=812252397n
assert(2n*u**4n>=R**4n && 2n*v**2n>=R**2n && 8n*w**10n>=R**10n)
const power=(p,j)=>ceil(H*p**BigInt(j),R**BigInt(j))
const last=75
for(let j=J;j<=last;j++){
  b.push(ceil(153n*power(u,j)+33n*power(v,j),100n))
}
const extra=require("node:fs").readFileSync("hybrid.txt","utf8").trim().split(/\r?\n/)
assert.equal(extra.length,24)
for(let i=0;i<extra.length;i++){
  const [j,m]=extra[i].split(" ")
  assert(+j===J+i && BigInt(m)>0n)
  b[j]=min(b[j],BigInt(m)*10n**15n)
}
assert(b.every(x=>x<=H) && u<R && v<R && w<R)
const D=[]
for(let j=J;j<=last;j++){
  let sum=residual+b[j]
  for(let k=1;k<=A;k++){
    sum+=ceil(mass[k]*max(b[j-k]??0n,b[j-k+1]??0n),H)
  }
  D[j]=min(sum,ceil(19278n*power(u,j)+11550n*power(w,j),1000n))
}
const tail=ceil(19278n*power(u,last+1)*R,1000n*(R-u))+
           ceil(11550n*power(w,last+1)*R,1000n*(R-w))
// Chen, Section 6. The estimates start at L=0, with separation >= .693.
const T=2800n, K=45000n
const count=t=>ceil(t*1000n,693n)+1n
const moment=(t,c)=>ceil(t*t*1000n,1386n)+t+c*count(t)
const I0=67n*count(T)*(H/10n**8n)+154n*moment(T,4n)*(H/10n**12n)
assert(2n*99n**50n>100n**50n && 100n*3n**56n*10n**18n<8n**56n)
const I1=3n*moment(K,3n)*(H/10n**12n)+H/10n**18n
const I2=ceil(H*12000000n,K**3n)+ceil(H*12000000n*1000n,1386n*K*K)
const flat=ceil(4n*(I0+I1+I2)+16n*111n*(H/10n**8n),9n)
function propagate(start){
  const F=Array(start).fill(0n)
  let peak=0n
  for(let j=start;j<=last;j++){
    F[j]=ceil(3n*F[j-2]+F[j-3],4n)+D[j]
    peak=max(peak,F[j])
  }
  return peak+tail+flat
}
const error=propagate(J), late=propagate(47)
console.log('Ceilings in millionths: E, residual, tail, flat, error from 29, error from 47')
console.log([E,residual,tail,flat,error,late].map(x=>ceil(x*1000000n,H).toString()).join(' '))
assert(error<=90n*H/1000n && late<=12156n*H/1000000n)
