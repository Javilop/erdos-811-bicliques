"""Check the 25-group construction for the biclique with two parts of size five.
Uses only Python 3.8+ and enumerates every finite first side.
"""
from itertools import combinations
from math import comb

STARTER = (3, 13, 2, 12, 14, 20, 11, 23, 24, 7, 10, 22)
Q = 25
K = 5


def require(ok, message):
    if not ok:
        raise ValueError(message)


def latin(starter):
    table = [[None]*Q for _ in range(Q)]
    for x in range(Q):
        table[x][x] = x
        for d, s in enumerate(starter, 1):
            y = (x+d) % Q
            c = (x-s) % Q
            require(table[x][y] is None and table[y][x] is None, "edge orientation")
            table[x][y] = table[y][x] = c
    for row in table:
        require(sorted(row) == list(range(Q)), "Latin property")
    return table


def balanced(table, d):
    # Check every incidence in the graph on Q*d+1 vertices.
    n = Q*d + 1
    for u in range(n):
        histogram = [0]*Q
        for v in range(n):
            if u == v:
                continue
            if u == n-1 or v == n-1:
                c = min(u, v)//d
            else:
                c = table[u//d][v//d]
            histogram[c] += 1
        require(histogram == [d]*Q, "balanced degrees")


def survives(table, side):
    # Build all Q+1 columns, including the diagonal letters and infinity.
    masks = [sum(1 << x for x in side)]
    for y in range(Q):
        masks.append(sum(1 << table[x][y] for x in side))
    full = (1 << Q)-1
    by_colour = [[] for _ in range(Q)]
    for mask in masks:
        t = mask
        while t:
            low = t & -t
            by_colour[low.bit_length()-1].append(mask)
            t -= low

    def cover(left):
        if not left:
            return True
        c = (left & -left).bit_length()-1
        for mask in by_colour[c]:
            if (mask & left) == mask and cover(left ^ mask):
                return True
        return False

    return cover(full)


if __name__ == "__main__":
    midpoint = latin(tuple((-13*d) % Q for d in range(1, 13)))
    require(survives(midpoint, range(K)), "positive midpoint control")
    table = latin(STARTER)
    for d in (1, 2, 3):
        balanced(table, d)
    count = 0
    for side in combinations(range(Q), K):
        require(not survives(table, side), f"rainbow projection at {side}")
        count += 1
    require(count == comb(Q, K) == 53130, "first-side count")
    print("Passed balance, positive control and exclusion over", count, "first sides")
