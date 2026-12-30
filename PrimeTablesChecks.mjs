// PrimeTables.md, Sections 3–5. Run with Node 22.
// Evaluate the complete stabilizer sum by matrix multiplication. Use 1 or
// Q = q^f for a linear form, including all common factors. No parity filter
// or admissible-path restriction is used in the matrices.
import assert from 'node:assert/strict'
const range = n => Array.from({length:n}, (_,i)=>i)
const eq = assert.equal
let rows=0, kernels=0, labels=0
function run(p,q,f,r,mod=0n) {
  const Q=BigInt(q)**BigInt(f), P=BigInt(p)
  eq(Q%P,1n)
  for(let i=1;i<f;i++) assert(BigInt(q)**BigInt(i)%P!==1n)
  const reduce=x=>mod ? (x%mod+mod)%mod : x
  const ix=x=>(x%p+p)%p
  const F=range(p), sum=row=>reduce(row.reduce((a,b)=>a+b,0n))
  const matrix=fn=>F.map(a=>F.map(b=>fn(a,b)))
  const scale=(M,t)=>M.map(row=>row.map(x=>reduce(x*t)))
  const add=(A,B)=>matrix((i,j)=>reduce(A[i][j]+B[i][j]))
  const act=(x,M)=>F.map(j=>sum(F.map(i=>x[i]*M[i][j])))
  const mul=(A,B)=>A.map(row=>act(row,B))
  const pointwise=(...ms)=>matrix((a,b)=>reduce(ms.reduce((t,M)=>t*M[a][b],1n)))
  const product=(...ms)=>ms.reduce(mul)
  const plus=ms=>ms.reduce(add)
  // Each W uses a fresh coordinate. Sum over all its values.
  const k=x=>ix(x) ? Q : 1n
  const weights=matrix((u,v)=>sum(F.map(w=>k(w)*k(w-u)*k(w-v))))
  const W=(u,v)=>weights[ix(u)][ix(v)]
  const kernelsAt=F.map(x=>matrix((a,b)=>{
    let t=1n
    for(const s of [-1,1]) t*=W(x,-s*(a-b))*W(a,-b)*W(x+s*a,-s*b)
    kernels++
    return reduce(t)
  }))
  const K=x=>kernelsAt[ix(x)], rev=x=>matrix((a,b)=>K(x)[a][ix(-b)])
  const B=(P-3n)*Q**3n+3n*Q**2n, C=(P-2n)*Q**3n+Q+Q**2n
  const D=(P-1n)*Q**3n+1n
  const delta=(D*B**2n)**2n-C**6n
  assert(delta<0n)
  const J=K(1)[1][1]
  for(const x of F) for(const a of F) for(const b of F) {
    const d=K(x)[a][b]-K(x)[a][ix(-b)]
    eq(reduce(d),reduce(x ? 0n : delta*BigInt(Number(a===b)-Number(a===ix(-b)))))
    eq(K(x)[a][b],K(x)[ix(-a)][ix(-b)])
    eq(K(x)[a][b],K(-x)[a][b])
  }
  const T=7*r+2+r%2
  const diff=reduce(Q*(P-1n)*delta**BigInt(T)*J**BigInt(7*r))
  assert(diff!==0n)
  const words=range(2**r)
  const totals=words.map(()=>0n)
  // The endpoints are indexed by the rows and columns of the matrices.
  // The other state is h_j. Sum out w_j, the free digit and the next
  // h-coordinate independently. All failed tests and arbitrary nonbinary
  // state values are included.
  for(const lam of F) {
    const mem=F.map(x=>pointwise(K(x),K(x-lam)))
    const ways=F.map(H=>plus(F.map(w=>mul(mem[w],mem[ix(H-w)]))))
    const digit=[0,1].map(bit=>F.map(x=>{
      const u=bit?0:x, v=bit?x:0
      const tag=pointwise(K(u+v),rev(u+2*v-lam),K(2*u+v-lam))
      return scale(mul(mem[x],tag),k(x))
    }))
    // The two endpoint equations are placed at the start and the end.
    const initial=F.map(h=>K(h-lam)[lam])
    const terminal=F.map(H=>r%2?mul(K(H),K(0)):K(H))
    const tail=matrix((h,H)=>product(mem[h],mem[ix(h-H)],ways[H]))
    const front=digit.map(fan=>F.map(d=>plus(F.map(x=>mul(K(x-d),fan[x])))))
    const trans=front.map(head=>matrix((h,H)=>mul(head[ix(h-H)],tail[h][H])))
    const cache=[initial]
    for(let j=0;j<r;j++) {
      const next=[]
      for(const bit of [0,1]) for(const prev of cache) {
        next.push(F.map(H=>F.map(b=>sum(F.flatMap(h=>
          F.map(a=>prev[h][a]*trans[bit][h][H][a][b]))))))
      }
      cache.splice(0,cache.length,...next)
    }
    const local=cache.map(prev=>sum(F.map(h=>act(prev[h],terminal[h])[lam])))
    for(const m of words) {
      eq(reduce((P-1n)*(local[m]-local[0])),lam?reduce(diff*BigInt(m)):0n)
      totals[m]=reduce(totals[m]+local[m])
      labels++
    }
  }
  for(const m of words){
    eq(totals[m],reduce(totals[0]+diff*BigInt(m)))
    if(!mod) assert(totals[m]>0n)
    rows++
  }
  console.log({p,q,f,r,arithmetic:mod?String(mod):'exact',rows:words.length})
}
run(3,2,2,4)
run(3,7,1,3)
run(5,11,1,3)
run(7,2,3,3)
run(5,2,4,4,1000003n)
run(11,3,5,3,1000003n)
run(13,2,12,2,1000003n)
console.log({rows,kernels,labels})

// Section 2. A metabelian example with a noncentral 2-part of the
// derived subgroup and a nontrivial unipotent action on its 3-part.
// K = F_2^2 and W = F_3^2 + F_3. The quotient is C_3 times C_2^2.
// The first factor cycles the three nonzero elements of K and shears
// the first plane of W. The other two factors act by independent signs.
function lowerExample(){
  const G=[]
  for(const k of range(4)) for(const x of range(3)) for(const y of range(3))
    for(const z of range(3)) for(const b of range(3)) for(const a of range(4))
      G.push([k,x,y,z,b,a])
  const id=G[0].join()
  const mod3=n=>(n%3+3)%3
  function multiply([k,x,y,z,b,a],[l,u,v,w,c,h]){
    const s=a&1?-1:1, t=a&2?-1:1
    return [k^(l?1+(l-1+b)%3:0),mod3(x+s*(u+b*v)),mod3(y+s*v),
      mod3(z+t*w),(b+c)%3,a^h]
  }
  const roots=new Map()
  for(const g of G){
    const square=multiply(g,g)
    const cube=multiply(square,g)
    eq(multiply(cube,cube).join(),id)
    const key=square.join()
    roots.set(key,1+(roots.get(key)||0))
  }
  const byClass=new Map(), signatures=new Map()
  let tested=0
  for(const g of G){
    if(g.join()===id||multiply(multiply(g,g),g).join()!==id) continue
    const [,x,y,z,b]=g
    const d1=(b?y:x||y)?0:(b?1:2), d2=z?0:1
    const fixedK=b?1:4, sizeS=(d1?2:1)*(d2?2:1)
    const count=fixedK*(d1?1+3**d1:1)*(d2?4:1)
    eq(count,roots.get(g.join()))
    let central=0
    for(const h of G) if(multiply(h,g).join()===multiply(g,h).join()) central++
    let power=central
    while(power%3===0) power/=3
    eq(power,sizeS*fixedK)
    const key=[central,d1,d2].join()
    if(signatures.has(key)) eq(count,signatures.get(key))
    signatures.set(key,count)
    if(!byClass.has(central)) byClass.set(central,new Set())
    byClass.get(central).add(count)
    tested++
  }
  eq(tested,242)
  const max=Math.max(...[...byClass.values()].map(s=>s.size))
  assert(1<max&&max<=6)
  console.log({order:G.length,orderThree:tested,records:signatures.size,maxAtFixedClassSize:max})
}
lowerExample()

{
// Small standalone instances of the group/marking mechanism, without the chain.
// The forms are u, v, v plus a trivial line. Tally g^k directly for two periods.

for(const [p,q,f,poly] of [[2,3,1,0],[3,2,2,7],[5,2,4,31]]) {
  const Q=q**f, n=q*Q**3*p**2;
  const indices=N=>Array.from({length:N},(_,i)=>i);
  const sum=(x,y)=>q===2?x^y:(x+y)%3;
  function step(x) {return q===3?(2*x)%3:(x<<1)^((x&(Q>>1))?poly:0);}
  const phi=indices(p).map(a=>indices(Q).map(x=>{
    for(let i=0;i<a;i++) x=step(x); return x;
  }));
  for(let i=0;i<Q;i++){
    assert.equal(step(phi[p-1][i]),i);
    for(let j=0;j<Q;j++) assert.equal(step(sum(i,j)),sum(step(i),step(j)));
    for(let a=1;a<p;a++) assert.equal(phi[a][i]===i,i===0);
  }
  const actors=indices(p), field=indices(Q);
  const target=(u,v,w,z,a,b)=>w===0&&z===1&&!a&&!b?(u===1&&v===0?1:u===0&&v===1?0:-1):-1;
  const counts=[0,1].map(()=>Array(2*p*q+1).fill(0)), central=[0,0], pq=[0,0];
  for(const i of field) for(const j of field) for(const k of field)
  for(const h of indices(q)) for(const a of actors) for(const b of actors) {
    if(phi[b][1]===1) central[0]++;
    if(phi[a][1]===1) central[1]++;
    let u=0,v=0,w=0,z=0,x=0,y=0,d=0;
    for(let l=1;l<=2*p*q;l++) {
      u=sum(u,phi[x][i]); v=sum(v,phi[y][j]); w=sum(w,phi[y][k]);
      z=(z+h)%q; x=(x+a)%p; y=(y+b)%p;
      if(!d && !(u||v||w||z||x||y)) d=l;
      if(l===p*q) assert(!(u||v||w||z||x||y));
      const row=target(u,v,w,z,x,y);
      if(row>=0) {
        counts[row][l]++;
        if(l===p&&(a||b)) {assert.equal(d,0); pq[row]++;}
      }
    }
    if((a||b)&&h) assert.equal(d,p*q);
  }
  for(let row=0;row<2;row++){
    const roots=1+(p-1)*Q**(1+row);
    assert.equal(n/central[row],p);
    assert.equal(pq[row],roots-1);
    for(let l=1;l<=2*p*q;l++) assert.equal(counts[row][l],l%q===0?0:l%p===0?roots:1);
  }
  console.log('p='+p+' q='+q+' |G|='+n+' k=1..'+2*p*q+' class='+p+' counts='+counts[0][p]+','+counts[1][p]);
}
}

{
// The binary construction in Section 6.
// Enumerate every actor coordinate, including both digit coordinates.
// Compare complete polynomials (by codimension) before substituting q.

const rows=[0b1100,0b1110,0b0000,0b1001];
const parity=Array.from({length:16},(_,n)=>(n^(n>>1)^(n>>2)^(n>>3))&1);
assert.deepEqual(parity.slice(0,5),[0,1,1,0,1]);
const raw=[0,1].map(l=>[0,1].map(s=>parity.map((_,z)=>{
  let d=0;
  for(const y of rows) for(let mask=0;mask<16;mask++)
    d+=s^parity[mask&(z^(l?y:0))];
  return d;
})));
const zero=(r)=>Array(66*r+1).fill(0);
for(let r=1;r<=4;r++) {
  const n=2**r, D=5*r-1, get=(i,j)=>(i>>j)&1;
  const H=[0,1].map(()=>Array.from({length:n},()=>zero(r)));
  for(let i=0;i<2**D;i++){
    const l=i&1;
    let h=l,a=0,d=0,must1=0,must0=0;
    for(let j=0;j<r;j++) {
      const g=j===r-1?0:get(i,1+j), b=j===r-1?(r&l):get(i,r+j);
      const off=2*r-1+3*j, w=get(i,off), u=get(i,off+1), v=get(i,off+2);
      const z=8*h+4*g+2*w+(u^v);
      d+=u+v+raw[l][a^b^u][z];
      must1|=v<<j; must0|=u<<j;
      h=g; a=b;
    }
    for(let m=0;m<n;m++) if(!(must0&m) && (m&must1)===must1) H[l][m][d]++;
  }
  let poly=zero(r); poly[1]=1;
  for(let j=0;j<r;j++) {
    const tmp=zero(r);
    poly.forEach((c,d)=>{if(c){tmp[d+40]+=c;tmp[d+24]-=c;}});
    poly=tmp;
  }
  for(let m=0;m<n;m++) {
    assert.deepEqual(H[0][m],H[0][0]);
    for(let d=0;d<=66*r;d++) assert.equal(H[1][m][d],H[1][0][d]+m*poly[d]);
    assert.equal(H[0][m].reduce((a,b)=>a+b)+H[1][m].reduce((a,b)=>a+b),2**(D-r));
  }
  console.log('p=2 r='+r+' checked all '+2**D+' actors, '+n+' rows, slope polynomial q(q^40-q^24)^r');
}
}
