/*
 * Independent exact-cover check of the projections for K_{6,6}.
 * Build with c++ -std=c++20 -O3 sixes_alt.cpp -o sixes_alt.
 */
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>

namespace {
constexpr int q = 35, n = 36;
constexpr int offset[] = {0, 28, 10, 21, 13, 22, 2, 4, 34, 32, 16, 20, 18, 1, 9, 25, 3, 33};
using Bits = std::uint64_t;
constexpr Bits bit(int x) { return Bits(1) << x; }
constexpr Bits all = bit(q)-1;
enum Case { finite, infinity, disjoint };

void demand(bool ok, const char* message) {
    if (!ok) {
        std::cerr << "Failed check for " << message << '\n';
        std::exit(EXIT_FAILURE);
    }
}

int colour(int x, int y) {
    demand(x != y, "different endpoints");
    if (x == q || y == q) return x == q ? y : x;
    int d = (y-x+q)%q;
    return (d <= 17 ? x+q-offset[d] : y+q-offset[q-d])%q;
}

struct Exact {
    std::array<Bits,n> columns{};
    std::array<Bits,q> appears{};

    void put(int y, Bits labels) {
        columns[y] = labels;
        for (Bits f = labels; f; f &= f-1) appears[std::countr_zero(f)] |= bit(y);
    }

    bool solve(Bits available) const {
        if (!available) return true;
        const int c = std::countr_zero(available);
        for (Bits ys = appears[c]; ys; ys &= ys-1) {
            Bits f = columns[std::countr_zero(ys)];
            if ((f & available) == f && solve(available ^ f)) return true;
        }
        return false;
    }
};

struct Search {
    Case kind;
    int fixed, extra, limit;
    std::uint64_t lists = 0;
    std::array<int,5> ordinary{};

    explicit Search(Case kind) : kind(kind), fixed(kind == infinity ? q : 0),
        extra(kind == finite ? 0 : q), limit(kind == finite ? n : q) {}

    bool cover() const {
        Bits taken = 0, forbidden = bit(fixed) | bit(extra);
        for (int x : ordinary) {
            taken |= bit(colour(x, fixed));
            forbidden |= bit(x);
        }
        demand(std::popcount(taken) == 5, "initial column size");
        Exact e;
        for (int y = 0; y < n; ++y) if (!(forbidden & bit(y))) {
            Bits c = bit(colour(extra, y));
            for (int x : ordinary) c |= bit(colour(x, y));
            demand(std::popcount(c) == 6, "ordinary column size");
            if (!(c & taken)) e.put(y,c);
        }
        return e.solve(all ^ taken);
    }

    void fill(int begin, int count) {
        if (count == 5) {
            ++lists;
            demand(!cover(), "forbidden exact cover");
            return;
        }
        for (int x = begin; x <= limit - (5-count); ++x) {
            ordinary[count] = x;
            fill(x+1,count+1);
        }
    }

    void run() {
        fill(kind == infinity ? 0 : 1,0);
        demand(lists == (kind == disjoint ? 278256 : 324632), "number of lists");
        std::cout << (kind == finite ? "Common finite" :
                      kind == infinity ? "Common infinity" : "Disjoint")
                  << " lists " << lists << '\n';
    }
};

void checks() {
    for (int x = 0; x < n; ++x) {
        Bits visited = 0;
        for (int y = 0; y < n; ++y) if (x != y) {
            demand(colour(x,y) == colour(y,x), "symmetry");
            visited |= bit(colour(x,y));
        }
        demand(visited == all,"one-factorization");
    }
    Exact e;
    for (int i = 0; i < 5; ++i) e.put(i, Bits(63) << (6*i));
    demand(e.solve(bit(30)-1), "positive control");
    demand(!e.solve(bit(31)-1), "negative control");
}
}

int main() {
    checks();
    for (Case kind : {finite, infinity, disjoint}) Search(kind).run();
    std::cout << "Passed one-factorization, controls and exact-cover exclusion\n";
}
