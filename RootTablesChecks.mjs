// Node 22, no dependencies. Finite checks for Sections 2–5 and 9.
// Evaluate (6) with the fixed dimensions in (4) modulo a small prime.
// No use of the proper-subset or path formulas in the enumeration.
import assert from 'node:assert/strict'

const mod=1000003
const seq=n=>Array.from({length:n},(_,i)=>i)
const sum=a=>a.reduce((x,y)=>x+y,0)
const prod=a=>a.reduce((x,y)=>x*y,1)
const gcd=(a,b)=>b?gcd(b,a%b):a
const lcm=(a,b)=>a/gcd(a,b)*b
const div=n=>seq(n).map(j=>j+1).filter(d=>n%d===0)
const mu=n=>n===1?1:-sum(div(n).slice(0,-1).map(mu))
const phi=n=>seq(n).filter(i=>gcd(i,n)===1).length
const cart=arrays=>arrays.reduce((v,a)=>v.flatMap(x=>a.map(y=>[...x,y])),[[]])
const norm=x=>((x%mod)+mod)%mod
function power(x,n) {
  assert(Number.isSafeInteger(n) && n>=0)
  let y=1
  while(n) {
    if(n%2) y=y*x%mod
    x=x*x%mod
    n=Math.floor(n/2)
  }
  return y
}
function pp(n,p) {
  let k=1
  while(n%(k*p)===0) k*=p
  return k
}

// Compute the two numbers in each primary component of W and all F(d).
function parameters(L,primes,p) {
  const R=245, ds=div(L), F=Object.fromEntries(ds.map(d=>[d,R]))
  let delta=1
  for (const l of primes) {
    const t=pp(L,l), payload=l===p?(p<5?5:1):0
    const h=t*l**(1+payload), k=l===p&&p>=5?p:1
    const A=l!==p?t:k===1?t+t/l:t/l
    let B=l!==p?l-2:2*h/(l*k)
    assert(Number.isInteger(A) && Number.isInteger(B))
    while((A+B)%(l-1)) B++
    delta*=h/l*(l-1)/k
    for (const d of ds) {
      const s=pp(d,l)
      F[d]*=A*h/s+B*(t/l)/Math.max(1,s/l)
    }
  }
  for (const d of ds) for(const l of primes) {
    assert(Number.isSafeInteger(F[d]) && F[d]>0 && F[d]<=F[1])
    assert.equal(F[d]%(l-1),0)
  }
  return {F,R:F[1],delta}
}

function verify(L,q) {
  const ds=div(L), blocks=ds.slice(1), primes=blocks.filter(p=>div(p).length===2)
  assert.equal(gcd(q,L),1)
  const M=phi(L), P=prod(primes), r=Math.ceil(Math.log2(2*M*ds.length+1))
  const data=blocks.map(e=>{
    const p=primes.filter(l=>e%l===0).at(-1)
    return {e,p,t:p<5?r:13*r+2,...parameters(L,primes,p)}
  })
  const R1=sum(data.map(z=>z.t*(z.R-z.delta)))
  const F0=d=>sum(data.map(z=>z.t*z.F[d]))
  // Regular copies shared between initial states. At a fixed j, the
  // homomorphism is constant until one of the active blocks drops out.
  const comp=data.map(({e,p})=>{
    const n=F0(e)/(p-1), a=Math.floor(n/(P/p)), b=n-a*(P/p)
    assert(Number.isInteger(n) && b>=0 && b<P/p)
    return {a,b,p,e}
  })
  const stops=[...new Set(comp.map(d=>d.a))].sort((a,b)=>a-b)
  function compensator(h) {
    let out=sum(comp.map(({b,p},i)=>h[i]?b*(p-1):0))
    let prev=0
    for(const j of stops) {
      const order=prod(primes.filter(l=>sum(comp.map(({a,p},i)=>
        a>=j&&p===l?h[i]:0))%l!==0))
      out+=(j-prev)*(P-P/order)
      prev=j
    }
    assert(Number.isSafeInteger(out))
    return out
  }
  for(const [i,d] of comp.entries()) {
    assert.equal(compensator(blocks.map((_,j)=>+(i===j))),F0(d.e))
  }
  let H=power(q,R1+M)
  for(const z of data) H=H*power(norm(power(q,z.delta)-1),z.t)%mod
  assert(H!==0)
  const rows=cart(blocks.map(()=>[0,1,-1])).map(vals=>{
    const s=Object.fromEntries([[1,0],...blocks.map((d,i)=>[d,vals[i]])])
    const m={}
    for(const d of blocks) {
      m[d]=(sum(div(d).map(f=>mu(d/f)*s[f]))+div(d).length)*M/phi(d)
      assert(Number.isInteger(m[d]) && m[d]>=0 && m[d]<2**r)
    }
    return {s,m}
  })
  let tests=0,negative=0
  for(const n of ds) {
    const b=gcd(n,P), residues=seq(b)
    // Running sums of the coordinates of the various Y_l via CRT.
    // For l not dividing n the coordinate is identically zero.
    const zero=()=>Array(b).fill(0)
    const one=()=>[1,...Array(b-1).fill(0)]
    function addScaled(x,y,v) {
      for(let i=0;i<b;i++) x[i]=(x[i]+v*y[i])%mod
    }
    function conv(x,y) {
      const z=zero()
      for(let i=0;i<b;i++) if(x[i]) for(let j=0;j<b;j++) {
        const u=(i+j)%b
        z[u]=(z[u]+x[i]*y[j])%mod
      }
      return z
    }
    const init=cart(comp.map(({p})=>seq(n%p===0?p:1))).map(h=>
      [h,power(q,compensator(h))])
    const total=rows.map(()=>0)
    for(const z of seq(L).filter(z=>z*n%L===0)) {
      const d=L/gcd(z,L)
      // Each block returns its complete distribution of residue sums.
      // The h chains are disjoint. Cache only identical digit strings.
      const parts=data.map(({e,p,t,F,R,delta})=>{
        const allowed=seq(n%p===0?p:1), active=e===d
        const lam=active?z/(L/e)%p:0
        if(active) assert(lam>0)
        const field=x=>(x%p+p)%p
        const cache=new Map(), pieces=new Map(), matrices=new Map()
        function slot(nonzero,sign,target) {
          const key=[nonzero,sign,target].join()
          if(cache.has(key)) return cache.get(key)
          const values=residues.map(y=>{
            let order=lcm(d,b/gcd(y,b))
            if(nonzero) order=lcm(order,p)
            let f
            if(!active) f=+(!nonzero && y===0)
            else f=primes.every(l=>b%l!==0 || y%l===(l===p?target:0))?sign:0
            if(f<0) negative++
            return power(q,R-F[order]+delta*(f-1))
          })
          cache.set(key,values)
          return values
        }
        // Kernel for the first and last endpoints of a large-prime block.
        const eq=(x,v)=>slot(!!x,+(x===v),0)
        function pair(x,record=false) {
          const key=[x,record].join()
          if(pieces.has(key)) return pieces.get(key)
          const entries=[2,3].map(extra=>{
            const sign=x===0||x===lam ? 1 : x===field(extra*lam)?-1:0
            return slot(!!x,sign,record?x:0)
          })
          const out=conv(...entries)
          pieces.set(key,out)
          return out
        }
        function matrix(j,bit) {
          const key=[j===0,j===r-1,bit].join()
          if(matrices.has(key)) return matrices.get(key)
          const mat=allowed.map(x=>allowed.map(y=>{
            const result=zero()
            for(const free of allowed) for(const w of allowed) {
              const u=bit?0:free, v=bit?free:0
              let part
              if(p<5) {
                const ends=(j!==0||x===lam)&&(j!==r-1||y===0)
                const tuple=[x,y,field(u+v),w]
                const path=[[1,1,0,0],[1,1,0,1],[1,0,1,0],[0,0,0,0]]
                  .some(row=>row.every((a,i)=>tuple[i]===field(a*lam)))
                part=slot(!!(x||y||u||v||w),+(ends&&path),u)
              } else {
                const factors=[
                  pair(x),pair(field(x-y)),pair(w),pair(field(y-w)),
                  eq(field(u+v-x+y),0),pair(u,true),pair(v)
                ]
                if(j===0) factors.push(eq(x,lam))
                if(j===r-1) factors.push(eq(y,0))
                part=factors.reduce(conv)
              }
              const exponent=free?M:0
              addScaled(result,part,power(q,exponent))
            }
            return result
          }))
          matrices.set(key,mat)
          return mat
        }
        const byDigit=new Map()
        return m=>{
          if(byDigit.has(m)) return byDigit.get(m)
          const result=allowed.map(start=>{
            let dp=allowed.map(x=>x===start?one():zero())
            for(let j=0;j<r;j++) {
              const mat=matrix(j,(m>>j)&1)
              dp=allowed.map(y=>{
                const out=zero()
                for(const x of allowed) addScaled(out,conv(dp[x],mat[x][y]),1)
                return out
              })
            }
            const end=zero()
            for(const row of dp) addScaled(end,row,1)
            return end
          })
          byDigit.set(m,result)
          return result
        }
      })
      let base
      for(const [i,{m}] of rows.entries()) {
        const pieces=parts.map((part,j)=>part(m[blocks[j]]))
        let value=0
        for(const [h,weight] of init) {
          const residue=pieces.map((dist,j)=>dist[h[j]]).reduce(conv)[0]
          value=(value+weight*residue)%mod
        }
        if(i===0) base=value
        const expected=d===1?0:H*(m[d]-rows[0].m[d])
        assert.equal(norm(value-base-expected),0,'selector '+[L,n,z,i])
        total[i]=(total[i]+value)%mod
        tests++
      }
    }
    for(const [i,{s}] of rows.entries())
      assert.equal(norm(total[i]-total[0]-M*H*s[n]),0,'column '+[L,n,i])
  }
  if(primes.some(p=>p>=5)) assert(negative>0)
  console.log({L,q,rows:rows.length,tests,negative})
}
for(const [L,q] of [[2,3],[3,2],[4,3],[5,2],[6,5],[10,3],[25,2]]) verify(L,q)

function localOrbits() {
  // Independently count coset orbits by searching for the first return of x.
  // K is generated by the vector gen. The first coordinate uses modulus a=l^v.
  let marks=0,flags=0;
  for(const [l,a,r] of [[2,2,7],[2,4,7],[3,3,7],[3,9,7],[5,5,3],[5,25,3],[7,7,3],[2,8,2],[3,27,2],[5,25,2]]){
    const h=a*l**(r-1), k=r===3?l:1, orders=div(a);
    const all=seq(h);
    // Use base-l digits after the axis, no carries.
    const digit=x=>seq(r-1).map(i=>Math.floor(x/a/l**i)%l);
    function scale(x,n){
      let z=x%a*n%a, d=Math.floor(x/a),w=a;
      while(d){z+=(d%l*n%l)*w; d=Math.floor(d/l);w*=l}
      return z;
    }
    const order=x=>orders.find(n=>!scale(x,n));
    for(const t of orders){
      const ws=t===1||r===2?[0]:[0,1,l**(r-1)-1];
      for(const w of ws){
        const z=(a/t)%a+a*w, K=new Set(seq(t).map(i=>scale(z,i)));
        const KP=new Set(all.filter(x=>K.has(scale(x,l))));
        const K0=new Set([...K].map(x=>scale(x,l)));
        assert.equal(K.size,t);
        const KP0=new Set(all.filter(x=>K0.has(scale(x,l))));
        const O=(x,S)=>orders.find(n=>S.has(scale(x,n)));
        const test=(x,S,B)=>S.size*(h/S.size/O(x,S))-B.size/l*(h/B.size/O(x,B));
        if(k>1 && t>1)assert(t%k===0 && KP.size%(l*k)===0);
        if(w)assert([...K0].every(x=>x<a));
        for(const x of all){
          const m=test(x,K,KP);
          assert.equal(m,h*(l-1)/l*Number(K.has(x)));
          const generated=t===1?m:m-test(x,K0,KP0);
          assert.equal(generated,h*(l-1)/l*Number(K.has(x)&&order(x)===t));
          marks++;
        }
        if(r===2){
          const list=t===1?[[K,1],[KP,-KP.size/l]]:[[K0,-t/l],[K,t],[KP0,KP0.size/l],[KP,-KP.size/l]];
          for(const y of all){
            let v=0;
            for(const [S,c] of list)if([...S].every(x=>(x%a*(y%a)+digit(x)[0]*digit(y)[0]*a/l)%a===0)) v+=c;
            assert(Math.abs(v)<=a);flags++;
          }
        }
      }
    }
  }
  // Actual projection distribution for L=2, X=1. Compare sparse polynomials, no reduction.
  function hist(bitmask){
    const {R,F,delta}=parameters(2,[2],2), H=new Map();
    for(let z=0;z<=1;z++)for(let mask=0;mask<4096;mask++){
      const b=j=>mask>>j&1, y=[b(10),b(11),b(10)^b(11)];
      let e=b(0)*3*F[2];
      for(let j=0;j<3;j++){
        const bit=bitmask>>j&1, h=b(j),k=b(j+1),w=b(7+j),u=(1-bit)*b(4+j),v=bit*b(4+j);
        const zero=!(h||k||w||u||v||y[j]);
        const ok=(!j?h:true)&&(j===2?!k:true)&&y[j]===u&&
          (h&&k&&!(u^v)||h&&!k&&(u^v)&&!w||!h&&!k&&!(u^v)&&!w);
        e+=u+v+R-F[z||!zero?2:1]-delta+delta*Number(z?ok:zero);
      }
      H.set(e,(H.get(e)||0)+1);
    }
    return H;
  }
  const {R,F,delta}=parameters(2,[2],2);
  for(const m of [1,3]){
    const h=hist(m);
    for(const [k,v] of hist(2))h.set(k,(h.get(k)||0)-v);
    for(const [i,c] of [-1,3,-3,1].entries()){
      const k=3*(R-delta)+1+delta*i;
      h.set(k,(h.get(k)||0)-(m-2)*c);
    }
    assert([...h.values()].every(x=>x===0));
  }
  console.log({marks,flags,exactRows:3})
}
localOrbits()

// Compare the power sum (12)–(13) with (15)–(17) on entire cycle types.
// The coefficients for f > 1 are formal. Test (19) by enumeration as well.
// The small triples are input sizes for the cycle calculations only.
function degreeChecks() {
  const range=n=>Array.from({length:n},(_,i)=>i+1);
  const gcd=(a,b)=>b?gcd(b,a%b):a, lcm=(a,b)=>a/gcd(a,b)*b;
  const divs=Array.from({length:81},(_,n)=>range(n).filter(d=>!(n%d)));
  const primes=n=>divs[n].filter(d=>divs[d].length===2);
  const prod=a=>a.reduce((x,y)=>x*y,1);
  const pp=(p,n)=>n%p?1:p*pp(p,n/p);
  const rad=n=>prod(primes(n)), mu=n=>n!==rad(n)?0:(-1)**primes(n).length;
  const rho=n=>n===1?1:primes(n).reduce((x,p)=>x+pp(p,n),0);
  function* types(n,b=1,a=[]){
   if(!n)yield a;
   for(let j=b;j<=n;j++)yield*types(n-j,j,a.concat(j));
  }
  const fac=n=>n?BigInt(n)*fac(n-1):1n;
  function count(g,cyc){
   let z=1n;
   for(const x of new Set(cyc))z*=fac(cyc.filter(y=>x===y).length);
   for(const x of cyc)z*=BigInt(x);
   assert(fac(g)%z===0n);
   return fac(g)/z;
  }
  let tested=0,kernels=0,att=0,missing=0,improved=0;
  const orders=[[4,2,1],[6,2,3],[8,2,4],[10,5,2],[12,2,3],[12,3,4],[15,5,3],[16,2,8],
   [18,2,9],[18,3,2],[20,5,4],[21,3,7],[24,2,3],[24,3,8],[28,2,7],[30,5,6],[30,2,15],[30,3,10]];
  for(const [g,q,L] of orders){
   const ty=[...types(g)];
   assert.equal(ty.reduce((a,t)=>a+count(g,t),0n),fac(g));
   for(const m of range(60)){
    const N=m/pp(q,m),Q=q*pp(q,m),M=rad(gcd(N,L)),max=primes(M);
    const ds=divs[M],ks=divs[N].filter(k=>mu(k)).map(k=>[k,mu(k)]), seen=new Set();
    const lengths=ks.map(([k])=>[0,...range(g).map(j=>j/gcd(j,m/k))]);
    const direct=new Int32Array(L+1);
    for(const t of ty){
     direct.fill(0);
     for(let a=0;a<ks.length;a++){
      const [k,sign]=ks[a],f=lengths[a][t[0]]/q;
      if(f>1&&Number.isInteger(f)&&L%f===0&&k%f===0&&t.every(j=>lengths[a][j]===q*f))direct[f]+=sign;
     }
     let T=0;
     if(t.every(j=>j%Q===0&&N%(j/Q)===0) && t.reduce(lcm,1)===Q*N){
      T=prod(max.filter(p=>t.every(j=>j%(Q*pp(p,N))===0)));
      seen.add(T);
     }
     for(const f of ds)if(f>1)assert.equal(direct[f],T&&T%f===0?mu(f):0);
     tested++;
    }
    for(const T of ds){
     const F=prod(primes(T).map(p=>pp(p,N))),R=N/F;
     const bound=rho(R)+Number(primes(R).length===1 && M%primes(R)[0]===0);
     const possible=g%(Q*F)===0&&g/(Q*F)>=bound;
     assert.equal(possible,seen.has(T));att++;
    }
    const all=ds.slice(1).every(T=>seen.has(T));
    const F=prod(max.map(p=>pp(p,N)));
    assert.equal(all,M===1||g%(Q*F)===0&&g/(Q*F)>=Math.max(rho(N/F),max.length>=2?2:1));
    if(!all)missing++;
    if(M>1&&all&&(g%(q*m)!==0||g<2*q*m))improved++;
    kernels++;
   }
  }
  // Independent direct test of the induction/inversion identity including
  // inertia generated by a transposition. G acts regularly by cyclic shifts.
  const compose=(x,y)=>y.map(i=>x[i]);
  const eq=(x,y)=>x.every((v,i)=>v===y[i]);
  const inv=x=>x.map((_,i)=>x.indexOf(i));
  function* perms(a,b=[]){if(!a.length)yield b;for(const i of a)yield*perms(a.filter(j=>i!==j),b.concat(i))}
  let orbits=0;
  for(const g of [3,4,5,6]){
   const id=range(g).map(i=>i-1),sw=[1,0,...id.slice(2)],H=[...perms(id)];
   const canon=x=>{const j=x.indexOf(0);return x.slice(j).concat(x.slice(0,j))};
   const key=x=>x.join('');
   const reps=H.filter(x=>!x[0]), byKey=new Map(reps.map((x,i)=>[key(x),i]));
   const act=(x,y)=>byKey.get(key(canon(compose(x,y))));
   const rel=(x,y)=>compose(inv(y),compose(x,y))[0];
   // U for the indicator of each individual group element, computed from
   // fixed cosets only. Compare direct counts of degree-m orbits.
   for(const I of [[id],[id,sw]]) for(const xi of H){
    if(I.length>1&&!eq(compose(xi,sw),compose(sw,xi)))continue;
    const powers=[id];for(let n=1;n<=18;n++)powers.push(compose(xi,powers.at(-1)));
    const left=Array.from({length:19},()=>id.map(()=>0)),visited=new Set();
    for(const [i,y] of reps.entries()){
     if(visited.has(i))continue;
     let b=0,found;do{
      for(const s of I)visited.add(act(compose(powers[b],s),y));
      b++;assert(b<=18);found=I.map(s=>compose(powers[b],s)).find(w=>act(w,y)===i);
     }while(!found);
     left[b][rel(found,y)]+=b*I.length;
    }
    for(const m of range(18)){
     const right=id.map(()=>0);
     for(const k of divs[m])if(mu(k))for(const s of I){
      const w=compose(powers[m/k],s);
      for(let i=0;i<reps.length;i++)if(act(w,reps[i])===i)right[k*rel(w,reps[i])%g]+=mu(k);
     }
     assert.deepEqual(left[m],right);orbits++;
    }
   }
  }
  console.log({tested,kernels,att,missing,improved,orbits});
}
degreeChecks()
