"""Check the 12-group quotient for K_{2,2,2}. Python 3.8+."""
from collections import Counter
from itertools import combinations
from math import comb

# Each off-diagonal entry is a colour. The placeholder on the diagonal is ignored.
MATRIX = (
    (0, 3, 7, 10, 0, 4, 6, 2, 9, 5, 1, 8),
    (3, 0, 4, 2, 6, 9, 10, 1, 5, 7, 8, 0),
    (7, 4, 0, 9, 1, 3, 2, 6, 0, 8, 10, 5),
    (10, 2, 9, 0, 7, 5, 3, 8, 1, 6, 0, 4),
    (0, 6, 1, 7, 0, 8, 5, 4, 10, 2, 9, 3),
    (4, 9, 3, 5, 8, 0, 1, 0, 2, 10, 6, 7),
    (6, 10, 2, 3, 5, 1, 0, 7, 8, 0, 4, 9),
    (2, 1, 6, 8, 4, 0, 7, 0, 3, 9, 5, 10),
    (9, 5, 0, 1, 10, 2, 8, 3, 0, 4, 7, 6),
    (5, 7, 8, 6, 2, 10, 0, 9, 4, 0, 3, 1),
    (1, 8, 10, 0, 9, 6, 4, 5, 7, 3, 0, 2),
    (8, 0, 5, 4, 3, 7, 9, 10, 6, 1, 2, 0),
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def matchings(letters):
    if not letters:
        yield ()
        return
    for i in range(1, len(letters)):
        edge = (letters[0], letters[i])
        rest = letters[1:i] + letters[i+1:]
        for tail in matchings(rest):
            yield (edge,) + tail


def histogram(table):
    letters = range(12)
    require(len(table) == 12 and all(len(row) == 12 for row in table), "order")
    for x in letters:
        require(all(table[x][y] == table[y][x] for y in letters), "symmetry")
        require({table[x][y] for y in letters if y != x} == set(range(11)), "degree")
    counts = Counter()
    for six in combinations(letters, 6):
        edges = set(combinations(six, 2))
        for missing in matchings(six):
            cross = edges.difference(missing)
            require(len(cross) == 12, "edge count")
            counts[len({table[x][y] for x, y in cross})] += 1
    require(sum(counts.values()) == comb(12, 6)*15, "number of copies")
    return counts


if __name__ == "__main__":
    polygon = [[(6*(x+y)) % 11 if max(x,y) < 11 else min(x,y)
                for x in range(12)] for y in range(12)]
    require(histogram(polygon)[11] > 0, "positive midpoint control")
    result = histogram(MATRIX)
    print("Histogram by number of colours", sorted(result.items()))
    require(max(result) <= 10, "forbidden 11-colour copy")
    print("Passed balance, positive control and exclusion over", sum(result.values()), "copies")
