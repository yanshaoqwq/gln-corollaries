// g++ -std=c++17 -O3 -Wall -Wextra -pedantic classify.cpp -o classify
// Exhaust all admissible fibre sums and ternary fibres. No input files.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <tuple>
#include <vector>

namespace {
void check(bool condition) {
    if (!condition) throw std::runtime_error("classification check failed");
}

// Z[w], w^2 + w + 1 = 0.
struct Z {
    int a = 0, b = 0;
    Z operator+(Z c) const { return {a+c.a, b+c.b}; }
    Z operator-() const { return {-a, -b}; }
    Z operator*(Z c) const { return {a*c.a-b*c.b, a*c.b+b*c.a-b*c.b}; }
    Z bar() const { return {a-b, -b}; }
    bool operator==(Z c) const { return a == c.a && b == c.b; }
    bool operator<(Z c) const { return std::tie(a,b) < std::tie(c.a,c.b); }
};
constexpr Z one{1,0}, w{0,1}, ww{-1,-1};
constexpr Z roots[3] = {one, w, ww};
using Triple = std::array<Z,3>;
using Matrix = std::array<Triple,3>;
using Counts = std::array<int,28>;
using Lines = std::map<Triple,Counts>;

// A common key for proportional nonzero rows, without algebraic division.
Triple key(Triple row) {
    const Z pivot = *std::find_if(row.begin(), row.end(), [](Z v){return !(v == Z{});});
    int g = 0;
    for (Z& z : row) {
        z = z * pivot.bar();
        g = std::gcd(g, std::gcd(z.a,z.b));
    }
    for (Z& z : row) { z.a /= g; z.b /= g; }
    return row;
}

bool rankAtMostOne(const Matrix& m) {
    for (int i=0; i<3; ++i) for (int j=0; j<3; ++j) {
        int s = (i+1)%3, k = (j+1)%3;
        if (!(m[i][j]*m[s][k] == m[i][k]*m[s][j])) return false;
    }
    return true;
}

// D[x] is the central Fourier coefficient at (x,y).
// The three entries below lie on the cyclic diagonal (t,t+y).
Triple diagonal(int e, int y, const Triple& D) {
    Triple A{};
    for (int t=0; t<3; ++t) for (int x=0; x<3; ++x)
        A[t] = A[t] + roots[(6-t*x+e*((t+y)/3))%3]*D[x];
    return A;
}
Matrix assemble(const Triple& A, const Triple& B, const Triple& C) {
    return {{{A[0],B[0],C[0]}, {C[1],A[1],B[1]}, {B[2],C[2],A[2]}}};
}
int level(int d, int x, int y) {
    return d == 0 ? y : (x+(d-1)*y)%3;
}
struct Fibre { Z D; int weight; };
using Alphabet = std::array<std::vector<Fibre>,7>;
Alphabet alphabet() {
    Alphabet f;
    for (int a=-1; a<=1; ++a) for (int b=-1; b<=1; ++b) for (int c=-1; c<=1; ++c)
        f[3+a+b+c].push_back({{a-c,b-c}, a*a+b*b+c*c});
    return f;
}
struct Slice { Triple diag; int weight; };
std::int64_t visited = 0;

// d = -1 uses the zero fibre sums. The four other tables contain only
// nonzero triples of sums. The zero-sum table is later added to each.
Lines enumerate(int e, int d) {
    const auto f = alphabet();
    Lines result;
    for (int i=-3; i<=3; ++i) for (int j=-3; j<=3; ++j) {
        if (i+j < -3 || i+j > 3 || ((i == 0 && j == 0) != (d == -1))) continue;
        int k[3] = {i,j,-i-j};
        std::vector<Slice> part[3];
        for (int y=0; y<3; ++y) {
            auto choices = [&](int x) -> const std::vector<Fibre>& {
                return f[3+k[level(std::max(d,0),x,y)]];
            };
            for (auto a : choices(0)) for (auto b : choices(1)) for (auto c : choices(2))
                part[y].push_back({diagonal(e,y,{a.D,b.D,c.D}),a.weight+b.weight+c.weight});
        }
        visited += std::int64_t(part[0].size())*part[1].size()*part[2].size();
        for (const auto& a : part[0]) for (const auto& b : part[1]) {
            const auto& A = a.diag;
            const auto& B = b.diag;
            const Z lhs = A[0]*A[1];
            for (const auto& c : part[2]) {
                const auto& C = c.diag;
                // Cheap necessary minor before checking all nine.
                if (!(lhs == B[0]*C[1])) continue;
                const Matrix m = assemble(A,B,C);
                if (!rankAtMostOne(m)) continue;
                for (const auto& row : m) if (row != Triple{}) {
                    ++result[key(row)][a.weight+b.weight+c.weight];
                    break;
                }
            }
        }
    }
    return result;
}

// Extra test for a Galois field with the exponent-three group.
// E(c) must be orthogonal row by row to h and have rank two.
// Meet the three y-slices at zero. Each slice is a 9-bit indicator.
struct Block { Triple diag, contribution; std::array<int,3> totals; };
std::int64_t zeroMatrices = 0, rankOneMatrices = 0;
void excludeRegular(int d, const Triple& h) {
    std::vector<Block> blocks[3];
    std::multimap<Triple,Block> last;
    for (int y=0; y<3; ++y) for (int u=0; u<512; ++u) {
        Block b{};
        Triple D{};
        for (int x=0; x<3; ++x) for (int z=0; z<3; ++z) if (u & (1 << (3*x+z))) {
            D[x] = D[x] + roots[z];
            ++b.totals[level(d,x,y)];
        }
        b.diag = diagonal(0,y,D);
        for (int t=0; t<3; ++t) b.contribution[t] = b.diag[t]*h[(t+y)%3].bar();
        if (y == 2) last.emplace(b.contribution,b);
        else blocks[y].push_back(b);
    }
    for (const auto& a : blocks[0]) for (const auto& b : blocks[1]) {
        Triple wanted{};
        for (int i=0; i<3; ++i) wanted[i] = -(a.contribution[i]+b.contribution[i]);
        auto range = last.equal_range(wanted);
        for (auto it=range.first; it!=range.second; ++it) {
            const auto& c = it->second;
            auto total = [&](int j){ return a.totals[j]+b.totals[j]+c.totals[j]; };
            if (total(0) != total(1) || total(0) != total(2)) continue;
            const Matrix M = assemble(a.diag,b.diag,c.diag);
            check(rankAtMostOne(M));
            if (M == Matrix{}) ++zeroMatrices;
            else ++rankOneMatrices;
        }
    }
}

using Profile = std::array<int,3>; // angle rank, #18, #24
using Summary = std::map<Profile,int>;
Summary classify(int e) {
    Summary summary;
    const Lines base = enumerate(e,-1);
    for (int d=-1; d<4; ++d) {
        Lines all = base;
        if (d >= 0) for (const auto& [h,c] : enumerate(e,d))
            for (int i=0; i<=27; ++i) all[h][i] += c[i];
        for (const auto& [h,c] : all) {
            if (std::accumulate(c.begin(),c.begin()+18,0)) continue;
            if (d < 0 && !c[18]) continue;
            check(std::accumulate(c.begin(),c.end(),0) == c[18]+c[24]);
            const Profile p{d < 0 ? 21 : 19, c[18]+(d < 0 ? 0 : 6), c[24]};
            ++summary[p];
            if (e == 0 && p == Profile{19,6,18}) excludeRegular(d,h);
        }
    }
    return summary;
}
} // namespace

int main() {
    // Only lines with at least one ternary vector of nonzero central transform.
    const Summary expected[2] = {
        {{ {19,6,18},216 }, { {19,24,0},648 }, { {19,24,18},108 }, { {21,18,0},108 }},
        {{ {19,6,18},81 }, { {19,24,0},189 }, { {21,18,0},27 }}
    };
    for (int e=0; e<=1; ++e) {
        const Summary s = classify(e);
        for (auto [p,n] : s)
            std::cout << e << "  (" << p[0] << ',' << p[1] << ',' << p[2] << ")  " << n << '\n';
        check(s == expected[e]);
    }
    std::cout << "Ternary assignments: " << visited << "\n"
              << "Matching indicators by rank: " << zeroMatrices << ' ' << rankOneMatrices << " 0\n";
    check(visited == 2LL*(40353607+4*(145502251-40353607)));
    check(zeroMatrices == 12096 && rankOneMatrices == 27216);
}
