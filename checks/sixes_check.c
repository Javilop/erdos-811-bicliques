/*
 * Check the cyclic one-factorization on 36 letters used for K_{6,6}.
 * Build with cc -O3 -std=c99 sixes_check.c -o sixes.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { Q = 35, N = 36, K = 6 };
typedef uint64_t Set;
static const int starter[17] = {
    28, 10, 21, 13, 22, 2, 4, 34, 32, 16, 20, 18, 1, 9, 25, 3, 33
};
static Set colour[N][N], neighbours[N];
static int row[K];
static uint64_t tested[2], visits[2][K], searches[2];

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
    for (int c = 0; c < Q; ++c) {
        colour[c][Q] = colour[Q][c] = bit(c);
        for (int d = 1; d <= 17; ++d) {
            /* The positive control uses the midpoint colouring. */
            int base = control ? (Q - (18*d)%Q) : starter[d-1];
            int x = (c + base) % Q, y = (x + d) % Q;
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
        require(used == bit(Q)-1 && !colour[i][i], "one occurrence per colour");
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

static int least(Set a) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_ctzll(a);
#else
    int n = 0;
    while (!(a & 1)) { a >>= 1; ++n; }
    return n;
#endif
}

static int clique(Set possible, int need, int kind) {
    ++visits[kind][need];
    if (need == 0) return 1;
    while (size(possible) >= need) {
        int i = least(possible);
        possible &= possible-1;
        if (clique(possible & neighbours[i], need-1, kind)) return 1;
    }
    return 0;
}

static int witness(int finite) {
    Set labels[N], in = 0;
    for (int j = 0; j < K; ++j) in |= bit(row[j]);
    for (int i = 0; i < N; ++i) {
        labels[i] = 0;
        for (int j = 0; j < K; ++j) labels[i] |= colour[i][row[j]];
    }
    for (int i = 0; i < N; ++i) {
        Set mask = 0;
        for (int j = 0; j < N; ++j)
            if (!(labels[i] & labels[j])) mask |= bit(j);
        neighbours[i] = mask;
    }
    const Set outside = (bit(N)-1) ^ in;

    /* Common letter. Its column contains the five non-diagonal entries. */
    for (int i = 0; i < K; ++i) {
        ++searches[0];
        if (clique(neighbours[row[i]] & outside, K-1, 0)) return 1;
    }
    /* Disjoint parts. Infinity belongs to the first side.
       The exceptional edge is from infinity to the chosen column. */
    if (finite < K) for (int i = 0; i < Q; ++i) if (outside & bit(i)) {
        Set fixed = labels[i] ^ colour[Q][i], ok = 0;
        for (int j = 0; j < Q; ++j)
            if (j != i && !(fixed & labels[j])) ok |= bit(j);
        ++searches[1];
        if (clique(ok & outside, K-1, 1)) return 1;
    }
    return 0;
}

/* Put a largest cyclic gap in the finite letters at the end. */
static int rows(int j, int finite, int longest) {
    if (j == finite) {
        if (Q-row[j-1] < longest) return 0;
        if (finite < K) row[K-1] = Q;
        ++tested[K-finite];
        return witness(finite);
    }
    for (int x = row[j-1]+1; x <= Q-(finite-j); ++x) {
        int gap = x-row[j-1];
        int updated = longest > gap ? longest : gap;
        if (x + updated > Q) break;
        row[j] = x;
        if (rows(j+1, finite, updated)) return 1;
    }
    return 0;
}

int main(void) {
    row[0] = 0;
    build(1);
    for (int i = 0; i < K; ++i) row[i] = i;
    require(witness(K), "positive midpoint control");

    build(0);
    for (int i = 0; i < 2; ++i) {
        tested[i] = searches[i] = 0;
        for (int j = 0; j < K; ++j) visits[i][j] = 0;
    }
    require(!rows(1, K, 0) && !rows(1, K-1, 0), "rainbow projection");
    require(tested[0] == 50160 && tested[1] == 9865, "row counts");
    const uint64_t expected[2][K] = {
        {360150, 4047679, 1835255, 26856, 143, 0},
        {295950, 2434998, 607286, 6678, 29, 0}
    };
    for (int i = 0; i < 2; ++i) for (int j = 0; j < K; ++j)
        require(visits[i][K-1-j] == expected[i][j], "search size by depth");
    printf("Rows without infinity %llu, with infinity %llu\n",
           (unsigned long long)tested[0], (unsigned long long)tested[1]);
    for (int i = 0; i < 2; ++i) {
        printf("%s calls by depth", i ? "Disjoint" : "Common-letter");
        for (int j = K-1; j >= 0; --j) printf(" %llu", (unsigned long long)visits[i][j]);
        printf("\n");
        require(visits[i][K-1] == searches[i], "search size");
    }
    puts("Passed balance, positive control and exclusion");
    return EXIT_SUCCESS;
}
