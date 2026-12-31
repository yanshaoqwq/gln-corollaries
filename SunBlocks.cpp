// Exact finite inputs for the dyadic estimates. No floating point.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <string>
#ifdef NDEBUG
#error Keep checks enabled
#endif
using namespace std;
using I=int64_t;
using U=uint32_t;
constexpr int J=29, B=8192;
constexpr U N=1u<<J;
static_assert(J<=30);
struct Bounds {
  int low=INT32_MAX,high=INT32_MIN;
  void include(I n){
    assert(n>=INT32_MIN && n<=INT32_MAX);
    low=min(low,int(n));
    high=max(high,int(n));
  }
};
struct Ratio {
  I num=0, den=1;
  void include(I k,I n) {
    if(k<0) k=-k;
    assert(k<=INT32_MAX);
    if(k*den>num*n) num=k,den=n;
  }
};
Bounds block[J][B];
Ratio cumul[J];
int main(){
  // Two additive functions from prime-power indicators.
  // omega counts multiplicity, singles counts primes dividing exactly once.
  // high bit in singles records divisibility by at least one prime cube.
  vector<uint8_t> omega(N),singles(N);
  for(U p=2;p<N;++p) if(!omega[p]){
    for(U n=p;n<N;n+=p) {
      ++omega[n];
      ++singles[n];
    }
    if(I(p)*p<N){
      const U square=p*p;
      for(U n=square;n<N;n+=square){ ++omega[n]; --singles[n]; }
      for(I k=I(square)*p;k<N;k*=p) {
        for(U n=U(k);n<N;n+=U(k)){++omega[n]; singles[n]|=128;}
      }
    }
  }
  I w=0,A=0;
  for(int j=0;j<J;++j) {
    U scale=1u<<j;
    for(U n=scale;n<scale*2;++n) {
      assert(omega[n]<=j && (singles[n]&127)<=omega[n]);
      w+=(omega[n]&1?-1:1)*(I(1)<<omega[n]);
      if(singles[n]<128) A+=(singles[n]&1?-1:1)*(I(1)<<singles[n]);
      cumul[j].include(A,n);
      U start=U(I(n-scale)*B/scale),stop=U((I(n+1-scale)*B-1)/scale);
      for(U k=start;k<=stop;k++) block[j][k].include(j&1?-w:w);
      if(n==3078) assert(w==-3045);
      if(n==3130) assert(w==-3113);
      if(n==6261) assert(w==6195);
    }
  }
  FILE* f=fopen("blocks.bin","wb");
  assert(f);
  auto put=[&](I n){
    assert(n>=INT32_MIN && n<=INT32_MAX);
    U x=U(n);
    for(int i=0;i<4;i++) {int status=fputc(int(x&255),f); assert(status!=EOF); x>>=8;}
  };
  put(J);put(B);
  for(int j=0;j<J;j++) {
    put(cumul[j].num);put(cumul[j].den);
    for(auto &v:block[j]) {assert(v.low<=v.high);put(v.low);put(v.high);}
  }
  int rc=fclose(f); assert(rc==0);
  printf("dyadic blocks J=%d B=%d   W(N-1)=%lld   A(N-1)=%lld\n",J,B,(long long)w,(long long)A);
}
