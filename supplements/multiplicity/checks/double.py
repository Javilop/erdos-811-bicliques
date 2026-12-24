"""Verify the additional two changes that can occur at a shared h."""
from collections import Counter
from itertools import combinations
from four_five import T, check
from repairs import H, LAST, ORD, linked


def pairs():
    possible = Counter()
    witnesses = {}
    seen = 0
    full = set(ORD)
    for I in combinations(ORD, 3):
        others = [j for j in ORD if j not in I]
        masks = {j:sum(1 << T[i][j] for i in I) for j in others}
        for J in combinations(others, 4):
            seen += 1
            a,b,c,d = J
            if (masks[a]|masks[b]|masks[c]|masks[d]).bit_count() != 12:
                continue
            inside = {T[i][j] for i in I for j in J}
            check(H not in inside and len(inside) == 12)
            border = set(I+J)
            overlap = inside & border
            check(overlap)
            if len(overlap) != 1:
                continue
            x, = overlap
            y, = full - inside - border
            possible[x,y] += 1
            witnesses[x,y] = (I,J)
    check(seen == 1763580)
    check(Counter(possible.values()) == {2:216,12:36})
    for x in ORD:
        for y in ORD:
            check(((x,y) in possible) == (not linked(x,y)))
    for (x,y),(I,J) in witnesses.items():
        check(LAST not in (x,y))
        # Perform both substitutions on a sample for every forbidden pair.
        entries = [H if i == H and j == x or i == x and j == H
                   else y if i == j == H else T[i][j]
                   for i in (*I,H) for j in (*J,H)]
        check(sorted(entries) == list(range(20)))
    print("Pairs of sets",seen,"repairs",sum(possible.values()),
          "distinct ordered colour pairs",len(possible))
    print("An incompatible pair", (0,3), "works on", witnesses[0,3], "with h added to both sides.")
    return witnesses


if __name__ == "__main__":
    pairs()
