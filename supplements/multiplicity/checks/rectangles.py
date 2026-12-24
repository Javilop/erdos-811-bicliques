"""Finite checks for the constant-diagonal Latin square."""
from collections import Counter
from itertools import combinations as choose, product
from pathlib import Path

S = range(12)
ALL = (1 << 12) - 1
PAIRS = ["01", "12", "47", "5b", "56", "0b", "29", "78", "68", "49", "3a"]
D = 3
CROSS = [c for c in S if c != D]
PATH = Path(__file__).with_name("square.txt")


def require(ok):
    if not ok:
        raise ArithmeticError("Finite check failed")


def read_table():
    t = tuple(tuple(int(x, 16) for x in line) for line in PATH.read_text().splitlines())
    require(len(t) == 12 and all(len(r) == 12 and set(r) == set(S) for r in t))
    require(all(t[i][j] == t[j][i] and t[i][i] == D for i in S for j in S))
    return t


def check_rectangles(t):
    hist = Counter()
    witnesses = Counter()
    for rows in choose(S, 3):
        for cols in choose(S, 4):
            q = Counter(t[i][j] for i in rows for j in cols)
            hist[len(q)] += 1
            if len(q) == 11:
                missing, = set(S) - set(q)
                for i in rows:
                    for j in cols:
                        if q[t[i][j]] == 2:
                            witnesses[i, j, missing] += 1
                            witnesses[j, i, missing] += 1
    print("Rectangle histogram", sorted(hist.items()))
    print("Number of completions", sorted(Counter(witnesses.values()).items()))
    require(hist == dict(zip(range(6, 12), [660, 5940, 30360, 40260, 25080, 6600])))
    require(Counter(witnesses.values()) == {16:660, 20:792})
    require(all(witnesses[i, j, c] in
                ((0,) if i == j or t[i][j] == c else (20,) if c == D else (16,20))
                for i, j, c in product(S, repeat=3)))


def constraints(t):
    # Reject a partial permutation as soon as its values on J are the complement
    # of a rainbow rectangle on J with one fewer row than the target.
    blocks = [[] for _ in S]
    for k in (3, 4):
        for J in choose(S, k):
            ban = set()
            for I in choose(S, 12 // k - 1):
                mask = 0
                for i in I:
                    for j in J:
                        mask |= 1 << t[i][j]
                if mask.bit_count() == 12 - k:
                    ban.add(ALL ^ mask)
            if ban:
                blocks[J[-1]].append((J[:-1], ban))
    return blocks


def check_words(t):
    blocks = constraints(t)
    lengths = [0]*13
    accepted = []
    word = [0]*12

    def visit(k, unused):
        lengths[k] += 1
        if k == 12:
            accepted.append(tuple(m.bit_length()-1 for m in word))
            return
        allowed = unused
        for js, bans in blocks[k]:
            partial = word[js[0]] | word[js[1]]
            if len(js) == 3:
                partial |= word[js[2]]
            for mask in bans:
                if mask & partial == partial:
                    allowed &= ~mask
            if not allowed:
                return
        while allowed:
            z = allowed & -allowed
            word[k] = z
            visit(k+1, unused ^ z)
            allowed ^= z

    visit(0, ALL)
    print("Compatible prefixes", *lengths)
    require(sorted(accepted) == sorted(t))
    return lengths


def special(t):
    types = [[] for _ in S]
    pairs = []
    for c, e in zip(CROSS, PAIRS, strict=True):
        i, j = (int(x, 16) for x in e)
        require(i < j and t[i][j] == c)
        pairs.append((i, j, c))
        types[i].append(c)
        types[j].append(c)
    for row in types:
        require(len(row) <= 2)
        row.extend([D]*(2-len(row)))
    require(Counter(c for row in types for c in row) == {c: 2 for c in S})
    counts = []
    for k in (3, 4):
        total = 0
        for J in choose(S, k):
            C = Counter(frozenset(r) for r in product(*(types[j] for j in J)) if len(set(r)) == k)
            for I in choose(S, 12//k-1):
                B = {t[i][j] for i in I for j in J}
                if len(B) == 12 - k:
                    total += C[frozenset(S) - B]
        counts.append(total)
    print("Completions at the extra vertex", *counts)
    require(counts[0]*2 + counts[1] == 420)
    return pairs, types


def build(t, pairs, types, d):
    require(d % 2 == 0 and d > 0)
    w = 12*d
    V = range(w+1)
    E = {(a, b): t[a//d][b//d] if b < w else D for a, b in choose(V, 2)}
    for i, j, c in pairs:
        for x in range(d//2):
            a = i*d + types[i].index(c)*(d//2) + x
            b = j*d + types[j].index(c)*(d//2) + x
            require(E[a, b] == c and E[a, w] == E[b, w] == D)
            E[a, b] = D
            E[a, w] = E[b, w] = c
    changes = [e for e, h in E.items() if w not in e and h != t[e[0]//d][e[1]//d]]
    require(len(changes)*2 == 11*d and len(set(sum(changes, ()))) == 11*d)
    require(all(Counter(E[min(a,b), max(a,b)] for b in V if a != b) == {c:d for c in S} for a in V))
    print("Balanced", w+1, "vertices,", len(changes), "ordinary changes")
    return E


if __name__ == "__main__":
    table = read_table()
    check_rectangles(table)
    pp, hh = special(table)
    for m in (2, 4, 6, 14):
        build(table, pp, hh, m)
    check_words(table)
