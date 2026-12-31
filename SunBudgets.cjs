'use strict'
// Upper bounds for the parts outside the signed finite calculation.
// All scales, interval endpoints and divisions use integers.
const assert=require('node:assert/strict')
const fs=require('node:fs')
const D=8191, J=29
const Q=10n**24n, L=3n*10n**9n
const up=(a,b)=>(a+b-1n)/b
const mul=(a,b)=>up(a*b,Q)
const f=(a,b)=>up(BigInt(a)*Q,BigInt(b))
const floorMul=(a,b)=>a*b/Q
// log(A/B), 1 <= A/B <= 2
function logSmall(A,B){
  assert(B<=A&&A<=2n*B)
  const v=f(A-B,A+B), w=mul(v,v)
  let term=v, sum=0n
  for(let j=1n;j<=49n;j+=2n){
    sum+=up(term,j)
    term=mul(term,w)
  }
  return 2n*sum+3n*term
}
const ln2=logSmall(2n,1n)
function logInv(n){
  let add=0n
  while(2n*n<Q){add+=ln2;n*=2n}
  return add+logSmall(Q,n)
}
const ps=[],mark=new Uint8Array(D+1)
for(let p=3;p<=D;p+=2)if(!mark[p]){
  for(let k=p*p;k<=D;k+=2*p)mark[k]=1
  let m=1
  while(2**(m+1)<=p)m++
  const frac=Q*2000n*BigInt(p-2**m)/(694n*BigInt(p+2**m))
  assert(frac>=0n&&frac<Q)
  ps.push([p,m,frac])
}
function budget(left,right){
  // l <= lambda <= h
  const l=left*Q/L,h=f(right,L), r=Q-l
  const R=[Q], Rd=[Q]
  for(let j=1;j<=29;j++){
    R.push(mul(R[j-1],r))
    Rd.push(floorMul(Rd[j-1],r))
  }
  let G=Q
  const weight=[...Array(D+1)].fill(0n)
  weight[1]=Q
  for(const [p,m,frac] of ps){
    const c=up(2n*mul(R[m-1],Q-floorMul(l,frac)),BigInt(p))
    G=mul(G,Q+up(h*c,Q-c))
    // Lower bound for the part retained at the SAME artificial weights.
    const first=floorMul(h,c)
    for(let k=1;k*p<=D;k+=2)weight[k*p]=floorMul(weight[k],k%p===0?c:first)
  }
  let included=0n
  for(let k=1;k<=D;k+=2)included+=weight[k]
  const omitted=G-included
  assert(omitted>=0n)
  let sum=logInv(l)
  for(let k=1;k<13;k++)sum-=Rd[k]/BigInt(k)
  const T=mul(2n*h,up(sum*Q,r)+mul(f(3,10000),R[28]))
  const Z=up(T*8192n,8190n)
  assert(Z<Q)
  const extra=mul(G,Z+up(3n*Z*Z,2n*(3n*Q-Z)))-T
  const composites=mul(f(116,100),omitted+extra)
  const prime=mul(mul(f(140,1000),up(2n*h*Q,Q-h)),R[29])
  const E=up(90n*Q,1000n)
  const shifted=mul(mul(E,R[29]),G-Q+T)
  return composites+prime+shifted
}
let out='',rows=0
for(let left=L/100000n;left<L/3n;){
  let right=left+left/80n
  if(right>L/3n)right=L/3n
  const parts=budget(left,right)
  out+=[left,right,up(parts*L,Q)].join(' ')+'\n'
  rows++
  left=right
}
fs.writeFileSync('budgets.txt',out)
console.log(rows,'closed bands with denominator',Number(L))
