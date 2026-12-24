/*
 * Independent packing check of the cyclic starter on 50 letters.
 * Build with c++ -std=c++20 -O3 sevens_alt.cpp -o sevens_alt.
 * Compute colours directly from the signed distance. Split according
 * to whether the two parts intersect, and if so at which type of letter.
 */
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

namespace {
using Mask = std::uint64_t;
constexpr int m = 49;
constexpr int s[25] = {
    0, 30, 36, 25, 17, 4, 5, 27, 48, 24, 10, 32, 1,
    3, 37, 46, 41, 18, 45, 23, 19, 26, 22, 6, 40
};
constexpr Mask bit(int i) { return Mask(1) << i; }
constexpr Mask all = bit(m)-1;
enum Kind { Disjoint, CommonFinite, CommonInfinite };
int a[7] = {};
Mask edge[50][50];
std::uint64_t counts[3] = {};

int label(int x, int y) {
    if (x == m) return y;
    if (y == m) return x;
    int d = (y-x+m)%m;
    return d <= 24 ? (x+m-s[d])%m : (y+m-s[m-d])%m;
}

void setup() {
    for (int x = 0; x <= m; ++x) {
        Mask used = 0;
        for (int y = 0; y <= m; ++y) if (x != y) {
            if (label(x,y) != label(y,x)) std::abort();
            edge[x][y] = bit(label(x,y));
            used |= edge[x][y];
        }
        if (used != all) std::abort();
    }
}

bool packing(const Mask *cols, int n, int need, Mask used) {
    if (!need) return true;
    for (int i = 0; i <= n-need; ++i) {
        if (cols[i] & used) continue;
        if (packing(cols+i+1, n-i-1, need-1, used|cols[i])) return true;
    }
    return false;
}

void inspect(Kind kind, Mask finite) {
    if (kind != CommonFinite) {
        // Keep only the least binary encoding among the cyclic translates.
        for (int i = 0; i < (kind == CommonInfinite ? 6 : 7); ++i) {
            int r = a[i];
            Mask translated = ((finite >> r) | (finite << (m-r))) & all;
            if (translated < finite) return;
        }
    }
    ++counts[kind];
    bool shared = kind != Disjoint;
    Mask base = 0, taken = finite;
    if (kind == CommonInfinite) {
        a[6] = m;
        taken |= bit(m);
        for (int i = 0; i < 6; ++i) base |= edge[a[i]][m];
    } else if (kind == CommonFinite) {
        for (int i = 1; i < 7; ++i) base |= edge[a[i]][0];
    }
    Mask cols[50], cover = base;
    int n = 0;
    for (int j = 0; j <= m; ++j) if (!(taken & bit(j))) {
        Mask colours = 0;
        for (int i : a) colours |= edge[i][j];
        if (!(colours & base)) {
            cols[n++] = colours;
            cover |= colours;
        }
    }
    if (std::popcount(cover) < (shared ? 48 : 49)) return;
    if (shared) {
        if (packing(cols,n,6,0)) std::abort();
    } else {
        // Every complete packing has a column containing colour zero.
        for (int i = 0; i < n; ++i)
            if ((cols[i] & 1) && packing(cols,n,6,cols[i])) std::abort();
    }
}

void rows(Kind kind, int used, Mask selected) {
    int wanted = kind == CommonInfinite ? 6 : 7;
    if (used == wanted) {
        inspect(kind, selected);
        return;
    }
    for (int x = a[used-1]+1; x <= m-(wanted-used); ++x) {
        a[used] = x;
        rows(kind,used+1,selected|bit(x));
    }
}
}

int main() {
    setup();
    Mask yes[] = {7, 8, 16, 5};
    Mask no[] = {7, 4, 2, 1};
    if (!packing(yes,4,3,0) || packing(no,4,4,0)) std::abort();
    rows(Disjoint,1,1);
    rows(CommonFinite,1,1);
    rows(CommonInfinite,1,1);
    if (counts[0] != 1753074 || counts[1] != 12271512 || counts[2] != 285384) std::abort();
    std::printf("Disjoint rows %llu, common finite %llu, common infinity %llu\n",
        static_cast<unsigned long long>(counts[0]),
        static_cast<unsigned long long>(counts[1]),
        static_cast<unsigned long long>(counts[2]));
    std::puts("No compatible packing in any of the three cases");
}
