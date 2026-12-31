'use strict';
// Integer certificates. No floating point root estimates or transcendental functions.
const assert = require('node:assert/strict');
const log = console.log;
const M = 2**20, D = 4096, Q = 10n**14n;
const omega = new Uint8Array(M);
let product = Q, prefix = 0n, cost = 0n, primes = 0;
const ceil = (a,b)=>(a+b-1n)/b;
function scaledRoot(num, den) {
  // floor of the twelfth root of num/den. Start above it, then use integer Newton.
  const n=num/den;
  let r=1n<<((BigInt(n.toString(2).length)+11n)/12n);
  for (;;) {
    const s=(11n*r+n/(r**11n))/12n;
    if(s>=r)break;
    r=s;
  }
  assert(r>=0n && r**12n*den<=num && (r+1n)**12n*den>num);
  return r;
}
function tail() {
  const Q12=Q**12n;
  for(let m=1;m<M;m+=2) {
    const prime=m>1 && omega[m]===0;
    if(prime) {
      ++primes;
      for(let r=m;r<M;r*=m)for(let j=r;j<M;j+=2*r)++omega[j];
    }
    const w=omega[m];
    const b=scaledRoot(Q12 << BigInt(19*w),BigInt(m)**19n);
    if(prime){
      assert(b+1n<Q);
      product=ceil(product*Q,Q-b-1n);
    }
    prefix+=b;
    cost+=3n**BigInt(w);
  }
  // For primes above M use sum b_p < (18/7)(M-1)^(-7/12) < 1/1000.
  assert(18000n**12n < 7n**12n*BigInt(M-1)**7n);
  const upper=ceil(1000n*product,999n);
  log('odd primes',primes,'scale',Q,'partial product upper',product,'full upper',upper);
  log('prefix lower at M-1',prefix,'tail upper',upper-prefix);
  log('odd correction numerator',cost,'denominator',3n**29n);
  assert((upper-prefix)*25n<Q);
  assert(cost*1000000n<3n**29n && 3**13>M);
}

// Matrix column j represents (l+r*t)^j (b+b*t)^(degree-j).
const zeros=n=>Array(n).fill(0n);
function linear(p,l,r) {
  const v=zeros(p.length+1);
  p.forEach((c,j)=>{ v[j]+=l*c; v[j+1]+=r*c; });
  return v;
}
function matrix(degree,l,r,b) {
  const rows=Array.from({length:degree+1},()=>zeros(degree+1));
  for(let j=0;j<=degree;j++){
    let p=[1n];
    for(let i=0;i<degree;i++)p=i<j?linear(p,l,r):linear(p,b,b);
    p.forEach((x,i)=>rows[i][j]=x);
  }
  return rows;
}
function verifier(name,degree,top,bottom) {
  const rows=matrix(degree,0n,top,bottom);
  let count=0;
  function prove(poly,id) {
    assert(poly.length===degree+1);
    for(let i=0;i<=degree;i++){
      let value=0n;
      for(let j=0;j<=i;j++)value+=poly[j]*rows[i][j];
      assert(value>=0n && (i<degree || value>0n), name+' '+id+' coefficient '+i);
    }
    ++count;
  }
  prove.report=()=>log(name,'polynomials',count,'degree',degree);
  return prove;
}

function initial(bound,d) {
  const p=zeros(d);
  p[0]=1n;
  for(let m=3;m<bound;m+=2){
    const j=32-Math.clz32(m)-omega[m];
    assert(j>=1 && j<d);
    p[j]+=j%2?-1n:1n;
  }
  return p;
}
// Group all jumps in D phase cells. At an interior jump the increment has
// both monomials of the same sign. Charge only increments of the adverse sign.
function strengthened() {
  const p=initial(M,20);
  log('phase zero at M-1',p.join(','));
  const at=Array.from({length:D},()=>zeros(20));
  const inside=Array.from({length:D},()=>zeros(20));
  for(let m=3;m<M;m+=2){
    const e=31-Math.clz32(m),d=e+1-omega[m];
    const index=e<=12?(m<<(12-e))-D:(m>>(e-12))-D;
    const arr=(e<=12?at:inside)[index];
    ++arr[d];
  }
  const check=verifier('R7(z)',20,1n,3n);
  const A=2n**32n;
  const scale=1000000n*BigInt(D)*A;
  const base=zeros(21);
  [1n,-2n,7n,-7n].forEach((v,j)=>{
    base[j]+=v*scale;base[j+1]+=v*scale;
  });
  base[7]-=3n**7n*(scale/25n);
  base[8]-=3n**7n*(scale/25n);
  base[18]-=3n**17n*(scale/1000000n);
  let jumps=0n;
  function update(c,arr,sign){
    for(let j=1;j<20;j++){
      const s=j%2?1n:-1n;
      if(!sign || sign===s){
        c[j]+=s*arr[j];c[j-1]+=s*arr[j];
        if(!sign)jumps+=arr[j];
      }
    }
  }
  for(let k=0;k<D;k++){
    update(p,at[k],0n);
    const num=A**12n*BigInt(D)**19n,den=BigInt(D+k)**19n;
    const r=scaledRoot(num,den);
    const upper=r**12n*den===num?r:r+1n;
    for(const sign of [1n,-1n]){
      const c=p.slice();
      update(c,inside[k],sign);
      const f=linear(c,BigInt(D-k),3n*BigInt(k));
      const mult=sign*upper*(scale/(BigInt(D)*A));
      check(base.map((v,i)=>v-mult*f[i]),[k,sign]);
    }
    update(p,inside[k],0n);
  }
  assert.equal(jumps,BigInt(M/2-1));
  log('profile jumps',jumps);
  check.report();
}
tail();
strengthened();
log('OK');
