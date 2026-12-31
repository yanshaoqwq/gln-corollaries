// Interval coefficient test for both signs and all real parameters.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using I = __int128_t;
using U = std::uint32_t;
constexpr U J=29, end=1u<<J, first=3078, stride=4096;
constexpr int scale=1565, correction=1497; // R7(z) + (1497/1565)(6z-2)z^3
using Counts=std::array<U,J>;
using Poly=std::array<I,J+4>;
static void demand(bool ok, const char* msg) {
    if(!ok){std::fprintf(stderr,"FAIL %s\n",msg);std::exit(1);}
}

// List all odd products in nonincreasing prime order, starting with the empty product.
// byte = number of entries. No individual decompositions are stored.
static std::vector<std::uint8_t> odd(end/2,255);
static std::vector<U> primes;
static void products(U m, U limit, unsigned k){
    demand(odd[m/2]==255 && k<J,"duplicate product or excessive degree");
    odd[m/2]=std::uint8_t(k);
    const U cap=(end-1)/m;
    for(U i=0;i<limit && primes[i]<=cap;++i)
        products(m*primes[i],i+1,k+1);
}
static void initOdd(){
    std::vector<bool> composite(end/2);
    for(U p=3;std::uint64_t(p)*p<end;p+=2)
        if(!composite[p/2])for(U m=p*p;m<end;m+=2*p)composite[m/2]=true;
    primes.reserve(30000000);
    for(U p=3;p<end;p+=2)if(!composite[p/2])primes.push_back(p);
    std::printf("odd primes %zu\n",primes.size());
    products(1,U(primes.size()),0);
    std::vector<U>().swap(primes);
}
static unsigned degree(U v){ // v positive
    const unsigned e=__builtin_ctz(v);
    return e+odd[(v>>e)/2];
}
static std::vector<Counts> prefix(end/stride);
static Counts through(U x){
    Counts h=prefix[x/stride];
    for(U v=x-x%stride+1;v<=x;++v)++h[degree(v)];
    return h;
}
static void histogram(const Counts& h){
    for(U j=0;j<J;++j)std::printf("%s%u",j?",":"",h[j]);
    std::puts("");
}
static void scan(){
    Counts h{};
    long long W=0,M=0;
    U X=0;
    std::uint64_t absSum=0;
    for(U x=1;x<end;++x){
        unsigned d=degree(x);
        demand(d<=31u-__builtin_clz(x),"invalid product length");
        ++h[d];
        if(x%stride==0)prefix[x/stride]=h;
        const long long mass=1LL<<d;
        absSum+=mass;
        W+=d%2?-mass:mass;
        if(x>=first && I(std::abs(W))*X>=I(M)*x) {M=std::abs(W); X=x;}
        if(x==3077)demand(W==-3109,"minimality");
        if(x==3077||x==3078||x==3130||x==4096||x==end-1){
            std::printf("x=%u W2=%lld h=",x,W); histogram(h);
        }
    }
    demand(absSum<(1ULL<<40),"weighted count guard");
    std::printf("sum 2^Omega=%llu; max |W2|/x=%lld/%u (last)\n",
                (unsigned long long)absSum,M,X);
    demand(M==3113&&X==3130,"critical ratio");
}
static Poly mul(const Poly& p,I c,I d){ // times c+d t
    Poly r{};
    for(unsigned i=0;i<r.size();i++)r[i]=c*p[i]+(i?d*p[i-1]:0);
    return r;
}
static Poly nextWeight(const Poly& p,int side){
    return mul(p,side,1+side); // numerator B=t or 1+2t
}
static int n;
static Poly w[2][J],binom,goal[2];
// A=4(1+t), z=B/A. w[h][j]=A^(n-j)B^j.
static void prepare(){
    binom={1};
    for(int k=0;k<n;k++)binom=mul(binom,1,1);
    for(int h=0;h<2;h++){
        for(int j=0;j<=n;j++){
            Poly v={1};
            for(int i=0;i<n-j;i++)v=mul(v,4,4);
            for(int i=0;i<j;i++)v=nextWeight(v,h);
            w[h][j]=v;
        }
        // goal = (1+t)^n * scale * A^4 R_f(B/A)
        const int coef[]={scale,-2*scale,7*scale,-7*scale-2*correction,6*correction};
        goal[h]={};
        for(int j=0;j<=4;j++){
            Poly v=binom;
            for(int i=j;i<4;i++)v=mul(v,4,4);
            for(int i=0;i<j;i++)v=nextWeight(v,h);
            for(int i=0;i<=n+4;i++)goal[h][i]+=v[i]*coef[j];
        }
    }
}
struct Stats {U cells=0,points=0,equalities=0; std::uint64_t covered=0;};
static bool accept(U L,U H,const Counts& low,const Counts& high,Stats& st){
    bool tied=false;
    for(int h=0;h<2;h++){
        const I factor=I(L)*(h?(1u<<n):L);
        Poly lo{},hi{};
        for(int j=0;j<=n;j++){
            I a=low[n-j],b=high[n-j];
            if(j%2){std::swap(a,b);a=-a;b=-b;}
            for(int i=0;i<=n;i++){
                lo[i]+=w[h][j][i]*a; hi[i]+=w[h][j][i]*b;
            }
        }
        {
            // 16 A^4 [1 - (s/16)(1-2z)] where s/16 <= L/2^n - 1.
            // s=0 on side 0.
            const int s=h?int(L>>(n-4))-16:0;
            for(Poly* v:{&lo,&hi}){
                for(int r=0;r<3;r++)*v=mul(*v,4,4);
                *v=mul(*v,64-2*s,64);
            }
            for(int i=0;i<=n+4;i++){
                const I target=goal[h][i]*factor*16;
                const I gap=target-scale*std::max(hi[i],-lo[i]);
                if(gap<0||(gap==0&&((h&&i==0)||i==n+4))){
                    if(gap==0&&h&&i==n+4&&L==3130&&H==3130){ tied=true;continue; }
                    if(L==H)std::fprintf(stderr,"single failure h=%d i=%d L=%u\n",h,i,L);
                    return false;
                }
            }
        }
    }
    st.equalities+=tied;
    return true;
}
static void partition(U L,U H,const Counts& low,const Counts& high,Stats& st){
    if(accept(L,H,low,high,st)){
        ++st.cells; st.points+=(L==H); st.covered+=H-L+1;
        return;
    }
    demand(L<H,"unresolved singleton");
    const U mid=L+(H-L)/2;
    Counts left=through(mid),right=left;
    ++right[degree(mid+1)];
    partition(L,mid,low,left,st);
    partition(mid+1,H,right,high,st);
}
int main(){
    initOdd();
    scan();
    Stats strong{};
    std::puts("n cumulative: cells and singletons");
    for(n=11;n<int(J);n++){
        prepare();
        U L=std::max(first,1u<<n),H=(2u<<n)-1;
        auto a=through(L),b=through(H);
        partition(L,H,a,b,strong);
        demand(strong.covered==H-first+1,"coverage");
        std::printf("%d %u %u\n",n,strong.cells,strong.points);
        std::fflush(stdout);
    }
    demand(strong.covered==end-first && strong.cells==1415 && strong.points==2 && strong.equalities==1,"unique tie");
    std::printf("OK covered=%llu ties=%u\n",(unsigned long long)strong.covered,strong.equalities);
}
