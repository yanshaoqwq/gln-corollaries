'use strict'
// Check the finite jumps and a dyadic estimate for all remaining jumps.
const assert = require('node:assert/strict')
const J = 12, M = 1 << J, Q = 7n**BigInt(J)
const om = new Uint8Array(M)
for(let p=3;p<M;p+=2) if (!om[p]) {
  for(let power=p;power<M;power*=p)
    for(let n=power;n<M;n+=2*power) om[n]++
}
let odd=0n, even=0n
const jump=Array(M).fill(0n)
for(let n=3;n<M;n+=2) {
  const e=31-Math.clz32(n), j=e+1-om[n]
  assert(j>=1 && j<=J)
  const weight=7n**BigInt(J-j)
  if(j%2) {
    odd+=weight
    jump[(n-(1<<e))<<(J-e)]+=8n*weight
  } else even+=weight
}
assert(odd*100n < 17n*Q && 8n*even*10n < 9n*Q)
assert(7n**5n > 2n**14n)
let sum=0n, cells=0
const d=BigInt(M)
for(let i=1;i<M;i++) if(jump[i]) {
  sum+=jump[i]
  const u=BigInt(i)
  // sum / Q + v/3 < (39/50) v (14/5 + (63/25) v)
  assert(1250n*(3n*sum*d*d+Q*u*d)<117n*Q*u*(70n*d+63n*u))
  cells++
}
console.log({odd,even,Q,cells})
const S=10n**18n, up=(a,b)=>(a+b-1n)/b
let tail=0n, far=0n
const start=400n
for(let e=BigInt(J);e<start;e++) {
  const L=2n**e, U=2n*L
  let k=0n, three=1n
  while(three*3n<U){three*=3n;k++}
  const den=7n**(e+1n-k)
  let best=up(8n*L*S,den)
  let h=0n, five=1n, b3=1n
  while(five*5n<U){h++;five*=5n}
  for(let b=1n;b<=k;b++) {
    while(b3*five>=U){h--;five/=5n}
    assert(b3*five<U && b3*five*5n>=U)
    const j=e+1n-(b-1n+h)
    b3*=3n
    const gap=b3-L%b3
    const test=up(8n*L*S,gap*den)+up(8n*L*S,7n**j)
    if(test<best)best=test
  }
  tail+=best
}
assert(3n**12n>2n**19n)
const num=2n**19n, denominator=7n**7n
assert(num<denominator)
for(let e=start;e<start+19n;e++)
  far+=up(8n*2n**e*S*denominator,(denominator-num)*7n**(e+1n-12n*(e+1n)/19n))
console.log({tail,far,S})
assert(3n*(tail+far)<S)
assert(39n*600n < 50n*(600n-17n*6n-25n))
assert(2n*39n*30n>50n*(27n+10n))
assert.deepEqual([odd,even,cells],[2341568803n,1551348330n,1045])
assert.deepEqual([tail,far],[300977771921649794n,5685165445406880n])
console.log('Finite jump inequalities and dyadic tail constants verified for the a >= 7 proof.')
