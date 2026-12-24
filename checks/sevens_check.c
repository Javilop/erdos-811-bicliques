/*
 * The cyclic starter at order 50 excludes K_{7,7} and its edge contraction.
 * Build with cc -O3 -std=c99 sevens_check.c -o sevens.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { M = 49, N = 50, K = 7 };
typedef uint64_t Set;
static const int starter[24] = {
    30, 36, 25, 17, 4, 5, 27, 48, 24, 10, 32, 1,
    3, 37, 46, 41, 18, 45, 23, 19, 26, 22, 6, 40
};
static Set colour[N][N], neighbours[N];
static int row[K];
static uint64_t tested[2], visits[K+1];

static void require(int ok, const char *description) {
    if (!ok) {
        fprintf(stderr, "Check failed for %s\n", description);
        exit(EXIT_FAILURE);
    }
}

static Set bit(int i) {
    return UINT64_C(1) << i;
}

static void build(int control) {
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < N; ++j) colour[i][j] = 0;
    for (int c = 0; c < M; ++c) {
        colour[c][M] = colour[M][c] = bit(c);
        for (int d = 1; d <= 24; ++d) {
            /* The control uses the midpoint colouring on the cyclic group. */
            int base = control ? (M - (25*d)%M) : starter[d-1];
            int x = (c + base) % M, y = (x + d) % M;
            colour[x][y] = colour[y][x] = bit(c);
        }
    }
    for (int i = 0; i < N; ++i) {
        Set used = 0;
        for (int j = 0; j < N; ++j) if (j != i) {
            Set c = colour[i][j];
            require(c && !(c & (c-1)) && !(used & c), "proper colouring");
            require(colour[j][i] == c, "symmetry");
            used |= c;
        }
        require(used == bit(M)-1 && !colour[i][i], "one occurrence per colour");
    }
}

static int size(Set a) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_popcountll(a);
#else
    int n = 0;
    for (; a; a &= a-1) ++n;
    return n;
#endif
}

/* Called only with a nonempty set. */
static int least(Set a) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_ctzll(a);
#else
    int n = 0;
    while (!(a & 1)) { a >>= 1; ++n; }
    return n;
#endif
}

/* Find a clique of the requested size in the disjointness graph. */
static int clique(Set possible, int need) {
    ++visits[need];
    if (need == 0) return 1;
    while (size(possible) >= need) {
        int i = least(possible);
        possible &= possible-1;
        if (clique(possible & neighbours[i], need-1)) return 1;
    }
    return 0;
}

static int witness(void) {
    Set labels[N];
    for (int i = 0; i < N; ++i) {
        labels[i] = 0;
        for (int j = 0; j < K; ++j) labels[i] |= colour[i][row[j]];
    }
    for (int i = 0; i < N; ++i) {
        neighbours[i] = 0;
        for (int j = i+1; j < N; ++j)
            if (!(labels[i] & labels[j])) neighbours[i] |= bit(j);
    }
    return clique(bit(N)-1, K);
}

/* Rows start at zero. Put a largest cyclic gap at the end.
 * The letter M denotes infinity and is added separately when needed. */
static void rows(int j, int finite, int longest) {
    if (j == finite) {
        if (M-row[j-1] < longest) return;
        if (finite < K) row[K-1] = M;
        ++tested[K-finite];
        require(!witness(), "rainbow projection");
        return;
    }
    for (int a = row[j-1]+1; a <= M-(finite-j); ++a) {
        int gap = a-row[j-1];
        int updated = longest > gap ? longest : gap;
        if (a+updated > M) break;
        row[j] = a;
        rows(j+1, finite, updated);
    }
}

int main(void) {
    build(1);
    /* In the midpoint colouring the subgroup and a transversal share zero. */
    for (int j = 0; j < K; ++j) row[j] = j*K;
    require(witness(), "positive control");
    build(0);
    for (int j = 0; j <= K; ++j) visits[j] = 0;
    row[0] = 0;
    rows(1, K, 0);
    rows(1, K-1, 0);
    require(tested[0] == 1873161 && tested[1] == 301368, "row counts");
    printf("Rows without infinity %llu, with infinity %llu\n",
           (unsigned long long)tested[0], (unsigned long long)tested[1]);
    const uint64_t expected[K+1] = {
        2174529, 95679276, 569104615, 198887961, 2402002, 7597, 14, 0
    };
    for (int j = 0; j <= K; ++j) require(visits[K-j] == expected[j], "search size");
    printf("Search calls by depth");
    for (int j = K; j >= 0; --j) printf(" %llu", (unsigned long long)visits[j]);
    puts("\nPassed balance, positive control and exclusion");
    return EXIT_SUCCESS;
}
