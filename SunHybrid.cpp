#include <cstdint>
#include <cstdio>
#include <algorithm>
#include <vector>
#include <cassert>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using namespace std;
using I=int64_t;
using Wide=__int128;
constexpr int G=256,J=29,N=1<<J;
int mt[J*G];
int idx(I x){
  assert(1<=x && x<N);
  const int j=31-__builtin_clz(unsigned(x));
  return (j-1)*G+int((x*G)>>j);
}
int cumul(int n){return n-n/4-n/9+n/36;}
I root(I x){
  I l=0,r=1LL<<27;
  while(r-l>1){
    I m=(l+r)/2;
    if(m*m<=x)l=m;else r=m;
  }
  return l;
}
I estimate(I l,I r){
  assert(N<=l && l<=r && r<(I(1)<<53));
  // Hyperbola pair, small a via 0.571 sqrt and squarefree weight.
  I low=r/N, end=root(r);
  I total=(8*571*(1+root(r))*(1+root(low))+2999)/3000;
  // Diagonal
  total+=(327*(end+1)+999)/1000;
  // Remaining a in groups with floor(r/a) lying in one Mertens bin.
  for(I a=low+1;a<=end;){
    I hi=r/a;
    int j=31-__builtin_clz(unsigned(hi));
    assert(j>=8);
    I unit=(I(1)<<j)/G;
    I last=min(end,r/((hi/unit)*unit));
    int left=idx(l/last),right=idx(hi);
    assert(a<=last && left<=right);
    int maxM=0;
    for(int k=left;k<=right;k++)maxM=max(maxM,mt[k]);
    total+=2LL*maxM*(cumul(int(last))-cumul(int(a-1)));
    a=last+1;
  }
  return I((Wide(1000000000)*total+l-1)/l);
}
void hybrid(){
  for(int j=29;j<=52;j++){
    I peak=0,step=(I(1)<<j)/G;
    for(int i=G;i<2*G;i++)
      peak=max(peak,estimate(i*step,(i+1)*step-1));
    printf("%d %lld\n",j,(long long)peak);
  }
}
int main(){
  vector<int8_t> mu(N,1);
  vector<uint8_t> marked(N);
  for(int p=2;p<N;p++)if(!marked[p]){
    for(int i=p;i<N;i+=p) {marked[i]=1; mu[i]=int8_t(-mu[i]);}
    if(I(p)*p<N)for(int i=p*p;i<N;i+=p*p)mu[i]=0;
  }
  int M=0;
  for(int i=1;i<N;i++){
    M+=mu[i];
    int k=idx(i);
    mt[k]=max(mt[k],abs(M));
  }
  hybrid();
}
