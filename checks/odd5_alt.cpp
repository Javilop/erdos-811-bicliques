/*
 * Independent test for the 25-group biclique example.
 * Compile with c++ -O3 -std=c++20 odd5_alt.cpp -o odd5_alt.
 */
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>

namespace {
constexpr int q=25, n=26, k=5;
using Bits=std::uint32_t;
using Side=std::array<int,k>;
constexpr Bits bit(int x) { return Bits(1)<<x; }
constexpr int offsets[]={0,3,13,2,12,14,20,11,23,24,7,10,22};
Bits table[n][n], adjacent[n];
int tested=0;

void require(bool ok,const char* text) {
    if (!ok) {
        std::cerr << "Failed check for " << text << '\n';
        std::exit(EXIT_FAILURE);
    }
}

void build(bool midpoint) {
    for (auto& row : table) for (auto& x : row) x=0;
    for (int c=0; c<q; ++c) {
        table[c][c]=table[q][c]=table[c][q]=bit(c);
        for (int d=1; d<=q/2; ++d) {
            int s=midpoint ? q-(13*d)%q : offsets[d];
            int x=(s+c)%q, y=(x+d)%q;
            table[x][y]=table[y][x]=bit(c);
        }
    }
    for (int x=0; x<q; ++x) {
        Bits seen=0;
        for (int y=0; y<q; ++y) {
            require(table[x][y]==table[y][x],"symmetry");
            seen|=table[x][y];
        }
        require(seen==bit(q)-1 && table[x][x]==bit(x),"idempotent Latin square");
    }
}

bool clique(Bits available,int missing) {
    if (!missing) return true;
    while (std::popcount(available)>=missing) {
        int i=std::countr_zero(available);
        available &= available-1;
        if (clique(available&adjacent[i],missing-1)) return true;
    }
    return false;
}

bool witness(const Side& side) {
    Bits labels[n]{};
    for (int i=0; i<n; ++i) for (int x : side) labels[i]|=table[x][i];
    for (int i=0; i<n; ++i) {
        adjacent[i]=0;
        for (int j=i+1; j<n; ++j) if (!(labels[i]&labels[j])) adjacent[i]|=bit(j);
    }
    return clique(bit(n)-1,k);
}

void lists(Side& a,int j,int longest) {
    if (j==k) {
        if (q-a[j-1]<longest) return;
        ++tested;
        require(!witness(a),"rainbow projection");
        return;
    }
    for (int x=a[j-1]+1; x<=q-(k-j); ++x) {
        int gap=x-a[j-1];
        int updated=gap>longest ? gap : longest;
        if (x+updated>q) break;
        a[j]=x;
        lists(a,j+1,updated);
    }
}
}

int main() {
    build(true);
    require(witness({0,1,2,3,4}),"midpoint control");
    build(false);
    Side a{};
    lists(a,1,0);
    require(tested==2323,"row count");
    std::cout << "Passed control and all " << tested << " normalized first sides\n";
}
