#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using namespace std;
using I=int64_t;
constexpr int halfBits=17, S=1<<halfBits;
constexpr I P=1LL<<29, endX=1LL<<34;
struct Update {I power, offset; unsigned short cost;};
int main(){
  vector<bool> marked(S);
  vector<Update> updates;
  for(int p=2;p<S;p++)if(!marked[p]){
    for(int i=p;i<S;i+=p)marked[i]=true;
    int logp=31-__builtin_clz(unsigned(p));
    // floor(log2 p) >= (3/5) log2 p by 2^(5 logp) >= p^3
    assert(logp>=2 || p*p*p<=32);
    for(I step=p;step<endX;step*=p){
      updates.push_back({step,(P+step-1)/step*step,static_cast<unsigned short>(64+logp)});
    }
  }
  // Low six bits record a lower bound for the logarithm of the part
  // supported on primes below S. This sum is < 34, so there is no carry.
  // Below 17 iff there is one further prime factor. See the proof.
  const I B=1<<16;
  vector<unsigned short> v(B);
  I w=62797201, best=0,arg=0;
  I weight[34];
  for(int j=0;j<34;j++)weight[j]=(I(1)<<j)*(j%2?-1:1);
  for(I base=P;base<endX;base+=B){
    fill(v.begin(),v.end(),0);
    for(auto &u:updates){
      I i=u.offset;
      for(;i<base+B;i+=u.power)v[i-base]+=u.cost;
      u.offset=i;
    }
    for(I n=base;n<base+B;n++){
      unsigned t=v[n-base], o=t/64+(t%64<halfBits);
      assert(o<34);
      w+=weight[o];
      assert(abs(w)*10000<=9782*n);
      if(abs(w)*10000>best*n){
        best=(abs(w)*10000+n-1)/n;
        arg=n;
      }
    }
    const I right=base+B;
    if((right&(right-1))==0){
      printf("through %lld, W=%lld, cap=%lld/10000 (last increase at %lld)\n",(long long)(right-1),(long long)w,(long long)best,(long long)arg);
      fflush(stdout);
    }
  }
}
