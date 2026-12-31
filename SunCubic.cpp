// Signed finite estimate on rectangles in (y,lambda). No real arithmetic.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <vector>
#include <algorithm>
#include <fstream>
#include <climits>
#ifdef NDEBUG
#error Keep checks enabled
#endif
using namespace std;
using I=int64_t;
using Wide=__int128;
constexpr I L=3000000000LL;
constexpr int B=8192, J=29, M=4096, H=512, K=13, D=(1<<K)-1;
constexpr int POW=60, EXP=7;
static_assert(B%M==0 && M%H==0 && D<2*M);
static_assert(J==29 && POW>=2*J && EXP>=7);
// All divisions for integer enclosures are directed.
I ceilDiv(Wide n,Wide d) {
  assert(d>0);
  Wide x=n>0?(n+d-1)/d:n/d;
  assert(-Wide(1LL<<57)<x && x<Wide(1LL<<57));
  return I(x);
}
I ceilMul(I a,I b){return ceilDiv(Wide(a)*b,L);}
I floorMul(I a,I b){return -ceilMul(-a,b);}
int read32(FILE* f){
  I v=0;
  for(int i=0;i<4;i++){int c=fgetc(f); assert(c>=0); v+=I(c)<<(8*i);}
  return int(v>INT_MAX?v-(I(1)<<32):v);
}
struct Pair {int lo,hi;};
struct Cell {
  Pair u[J+1]; // tail coefficient at j=J on scale 2^J
};
Cell cells[B];
void blocks(){
  FILE* f=fopen("blocks.bin","rb"); assert(f);
  assert(read32(f)==J && read32(f)==B);
  for(int j=0;j<J;j++){
    read32(f); read32(f);
    for(auto &cell:cells){
      auto &p=cell.u[j];
      p.lo=read32(f); p.hi=read32(f);
      assert(p.lo<=p.hi);
    }
  }
  assert(fgetc(f)==EOF); fclose(f);
  for(int b=0;b<B;b++){
    auto &c=cells[b];
    I lo=INT_MAX,hi=-INT_MAX;
    for(int j=0;j<J;j++){
      I a=c.u[j].lo,d=c.u[j].hi;
      assert(100*max(abs(a),abs(d))*B<=116*(I(1)<<j)*(B+b));
      if(j>=J-3){
        lo=min(lo,a*(1<<(J-j)));
        hi=max(hi,d*(1<<(J-j)));
      }
    }
    assert(lo>INT_MIN && hi<INT_MAX);
    c.u[J]={int(lo),int(hi)};
    // All alternating intervals among the known u_j, and the last triple.
    const I den=(I(1)<<J)*(B+b);
    assert((hi-lo)*B*1000<=den*28);
    for(int f=0;f<J;f++) {
      I x=0,y=0;
      for(int j=f;j<J;j++){
        I r=I(1)<<(J-j),a=c.u[j].lo,d=c.u[j].hi;
        x+=r*(j%2?-d:a);
        y+=r*(j%2?-a:d);
        assert(max(-x,y)*B*100<=den*158);
      }
    }
  }
}
struct Band {
  I l,h,rest,goal,lo[EXP][POW],hi[EXP][POW],cross;
};
vector<Band> bands,coarse;
constexpr int stride=12;
void makeBands(){
  ifstream f("budgets.txt");
  I prev=L/100000,l,h,v;
  while(f>>l>>h>>v){
    assert(l==prev && l<h && h<=L/3 && v>=0 && v<L);
    Band b{}; b.l=l; b.h=h; b.rest=v;
    for(int e=0;e<EXP;e++) for(int j=0;j<POW;j++){
      if(j==0){
        b.lo[e][j]=e?floorMul(b.lo[e-1][j],l):L;
        b.hi[e][j]=e?ceilMul(b.hi[e-1][j],h):L;
      }else{
        b.lo[e][j]=floorMul(b.lo[e][j-1],L-h);
        b.hi[e][j]=ceilMul(b.hi[e][j-1],L-l);
      }
    }
    // Round L*R((1-h/L)/2) down. R is increasing for 1/3 <= z <= 1/2.
    Wide z=L-h,a=L;
    b.goal=I((1565*(8*a*a*a-8*z*a*a+14*z*z*a)-9458*z*z*z)/(8*1565*a*a));
    bands.push_back(b);prev=h;
  }
  assert(prev==L/3 && f.eof() && bands.size()==839);
  // A group bound uses the hull of every monomial over its member bands.
  for(size_t i=0;i<bands.size();i+=stride){
    Band g=bands[i];
    for(size_t j=i+1;j<min(i+stride,bands.size());j++){
      const auto &d=bands[j];
      g.h=d.h;
      g.goal=min(g.goal,d.goal);
      g.rest=max(g.rest,d.rest);
      for(int e=1;e<EXP;e++)for(int k=0;k<POW;k++){
        g.hi[e][k]=max(g.hi[e][k],d.hi[e][k]);
        g.lo[e][k]=min(g.lo[e][k],d.lo[e][k]);
      }
    }
    coarse.push_back(g);
  }
}
int hist[H][J];
int mult[D+1],different[D+1];
void primeCounts(){
  // Odd multiples in a segmented sieve. Histogram and harmonic upper check.
  vector<int> primes;
  constexpr int W=1<<18;
  vector<uint8_t> composite(W/2);
  I harmon[J]={};
  for(int base=0;base<(1<<J);base+=W){
    fill(composite.begin(),composite.end(),0);
    if(!base){
      for(int p=3;p*p<(1<<J);p+=2) if(!composite[p/2]){
        primes.push_back(p);
        for(int n=p*p;n<W;n+=2*p)composite[n/2]=1;
        if(p<=D){
          for(int i=p;i<=D;i+=p)++different[i];
          for(I power=p;power<=D;power*=p)
            for(I i=power;i<=D;i+=power)++mult[i];
        }
      }
    }else for(int p:primes){
      int n=max(p*p,((base+p-1)/p)*p);
      if(n%2==0)n+=p;
      for(;n<base+W;n+=2*p)composite[(n-base)/2]=1;
    }
    for(int p=max(base+1,D+2);p<base+W;p+=2) if(!composite[(p-base)/2]){
      int k=31-__builtin_clz(unsigned(p));
      assert(K<=k && k<J);
      ++hist[((I(p)*H)>>k)-H][k];
      harmon[k]+=((1LL<<48)+p-1)/p;
    }
  }
  for(int k=K;k<J;k++) assert(harmon[k]*k<=(1LL<<48));
}
struct Polynomial {I a[EXP][POW];};
struct Bounds { Polynomial low,high; };
// Terms sharing h and Omega(d) have the same terminal index and k.
struct Group {
  int h,e,k;
  I lo[J+1],hi[J+1];
};
struct Shifted {
  int index[J+1][EXP][J+1]{};
  vector<Group> groups;
  void insert(const Cell &c,int h,int e,int k,I count){
    if(!count)return;
    assert(1<=h && h<=J && 1<=e && e+1<EXP && 0<=k && k<h);
    int &idx=index[h][e][k];
    if(!idx){
      idx=int(groups.size())+1;
      groups.push_back(Group{h,e,k,{},{}});
    }
    auto &a=groups[idx-1];
    for(int j=0;j<=J;j++){
      I p=c.u[j].lo,q=c.u[j].hi;
      a.lo[j]+=count*(count<0?q:p);
      a.hi[j]+=count*(count<0?p:q);
    }
  }
  void collect(int n,Bounds &v) const {
    for(const auto &a:groups){
      int t=min(n-a.h,J);
      assert(0<=t && a.k+t<POW);
      for(int j=0;j<=t;j++){
        int e=a.e+(j<t);
        v.low.a[e][a.k+j]+=a.lo[j];
        v.high.a[e][a.k+j]+=a.hi[j];
      }
    }
  }
};
// y in [b/M,(b+1)/M). For d/2^m in [v/w,u/w] and h=m+inc,
// z=2^h y/d has a lower endpoint possibly included and strict upper endpoint.
Cell window(int b,int inc,int v,int u,int w){
  I l=I(b)*B*w*(1+inc)/(M*u)-B;
  I h=(I(b+1)*B*w*(1+inc)-1)/(M*v)-B;
  assert(l>=0 && l<=h && h<B);
  Cell c=cells[l];
  for(int t=int(l)+1;t<=h;t++){
    for(int j=0;j<=J;j++){
      c.u[j].lo=min(c.u[j].lo,cells[t].u[j].lo);
      c.u[j].hi=max(c.u[j].hi,cells[t].u[j].hi);
    }
  }
  return c;
}
void signSum(int b,Shifted &v){
  // Each small d has a single h on this half-open interval.
  for(int d=3;d<=D;d+=2){
    int m=31-__builtin_clz(unsigned(d));
    int inc=(b*(1<<m)<M*d);
    assert(!inc || (b+1)*(1<<m)<=M*d);
    int k=m+inc-mult[d];
    Cell z=window(b,inc,d,d,1<<m);
    v.insert(z,m+inc,different[d],k,k%2?-1:1);
  }
  // Primes D<p<2^J. When the thresholds may overlap, use |Z|<=1.16.
  int cross=b*H/M;
  for(auto &g:coarse)g.cross=0;
  for(size_t t=0;t<bands.size();t++){
    auto &a=bands[t];
    I tmp=0;
    for(int k=K;k<J;k++){
      tmp+=ceilDiv(Wide(232)*hist[cross-H][k]*a.hi[1][k-1],I(100)<<k);
    }
    a.cross=tmp;
    auto &g=coarse[t/stride];
    g.cross=max(g.cross,tmp);
  }
  for(int p=H;p<2*H;p++)if(p!=cross){
    int inc=(p>cross);
    Cell z=window(b,inc,p,p+1,H);
    for(int k=K;k<J;k++){
      int j=k+inc-1;
      v.insert(z,k+inc,1,j,(j%2?-1:1)*hist[p-H][k]);
    }
  }
}

struct Peak {I value=-1,l=0,h=0; int b=0,sign=0;};
Peak worst,record[2*J+1];
void estimate(int b,int sign,const Bounds &v,int n0){
  constexpr I cap=L*9904/10000;
  const Cell base=window(b,0,1,1,1);
  const I t0=I(2000)*(b-M)*L/(694*(b+M));
  struct Entry { int e,k; I c; };
  Entry terms[EXP*POW];
  int count=0;
  for(int e=1;e<EXP;e++) for(int k=0;k<POW;k++){
    I n=sign>0?v.high.a[e][k]:-v.low.a[e][k];
    if(e==1 && k<J)n+=sign>0?base.u[k].hi:-I(base.u[k].lo);
    I a=ceilDiv(Wide(n)*M*L,Wide(n>=0?b:b+1)<<k);
    if(e==1 && k<J)a-=cap;
    if(a)terms[count++]={e,k,a};
  }
  auto bound=[&](const Band &band){
    Wide sum=Wide(cap)*L;
    for(int j=0;j<count;j++){
      auto [e,k,c]=terms[j];
      sum+=Wide(c)*(c<0?band.lo[e][k]:band.hi[e][k]);
    }
    I upper=ceilMul(max<I>(0,ceilDiv(sum,L)),L-floorMul(t0,band.l))+band.cross+band.rest;
    return Peak{upper+L-band.goal,band.l,band.h,b,sign};
  };
  auto note=[&](Peak r){
    if(r.value>worst.value)worst=r;
    if(r.value>record[n0].value)record[n0]=r;
  };
  for(size_t i=0;i<coarse.size();i++){
    auto p=bound(coarse[i]);
    if(p.value<L-1500000)note(p);
    else for(size_t j=i*stride;j<min((i+1)*stride,bands.size());j++)note(bound(bands[j]));
  }
}
int main(){
  blocks(); makeBands(); primeCounts();
  for(int b=M;b<2*M;b++){
    Shifted v{};
    signSum(b,v);
    for(int n=J;n<=2*J;n++){
      Bounds terms{};
      v.collect(n,terms);
      estimate(b,1,terms,n);
      estimate(b,-1,terms,n);
    }
    if(b%128==127){
      printf("through b=%d peak %lld\n",b,(long long)worst.value);
      fflush(stdout);
    }
  }
  for(int n=J;n<=2*J;n++){
    auto p=record[n];
    printf("n=%d %lld %lld..%lld b=%d sign=%d\n",n,(long long)p.value,(long long)p.l,(long long)p.h,p.b,p.sign);
  }
  printf("maximum scaled by %lld = %lld\n",(long long)L,(long long)worst.value);
  fflush(stdout);
  assert(worst.value<L);
}
