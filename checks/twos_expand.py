#!/usr/bin/env python3
"""Read the displayed quotient from the paper and expand a full example."""
from itertools import permutations
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def from_tex():
    text = (Path(__file__).resolve().parents[1] / "paper.tex").read_text()
    part = text.split(r"\label{thm:twos}", 1)[1]
    matrix = part.split(r"\begin{array}{rrrrrrrrrrrr}", 1)[1].split(r"\end{array}", 1)[0]
    table = []
    for line in matrix.strip().split(r"\\"):
        row = tuple(-1 if token.strip() == "-" else int(token) for token in line.split("&"))
        require(len(row) == 12, "matrix width")
        table.append(row)
    require(len(table) == 12, "matrix height")
    for x, row in enumerate(table):
        require(row[x] == -1 and sorted(row) == list(range(-1, 11)), "ordinary colours")
        require(all(row[y] == table[y][x] for y in range(12)), "matrix symmetry")
    return table


def labelled(table):
    # All injections, without first choosing a six-set or generating nonedges.
    masks = [[0 if c < 0 else 1 << c for c in row] for row in table]
    distribution = [0] * 12
    for a,b,c,d,e,f in permutations(range(12),6):
        x,y,z,t = masks[a],masks[b],masks[c],masks[d]
        used = (x[c] | x[d] | x[e] | x[f] | y[c] | y[d] | y[e] | y[f]
                | z[e] | z[f] | t[e] | t[f])
        distribution[used.bit_count()] += 1
    require(sum(distribution) == 665280, "number of injections")
    return distribution


def expand(table, s=12):
    # Pick h = 11. In its group, number the vertices 0 through d.
    # An ordinary group has indices 0 through d-1.
    d = s*(s-1)
    h = star = 11
    groups = range(h+1)
    members = [range(d + int(g == h)) for g in groups]

    def edge(g, i, j, k):
        if j < g:
            return edge(j, k, g, i)
        if g == j:
            if g == h and i//s == k//s and i//s < h:
                return table[h][i//s]
            return star
        if j == h and k == s*g + i//(s-1):
            return star
        return table[g][j]

    total = 0
    for g in groups:
        for i in members[g]:
            degrees = [0] * 12
            for j in groups:
                ordinary = set()
                for k in members[j]:
                    if (g,i) == (j,k):
                        continue
                    a = edge(g,i,j,k)
                    require(0 <= a <= 11, "colour range")
                    degrees[a] += 1
                    if a != star:
                        ordinary.add(a)
                    if g != j:
                        require(a in {table[g][j], star}, "unexpected cross colour")
                require(len(ordinary) <= 1, "two ordinary colours to one group")
            require(degrees == [d]*12, "balance")
            total += sum(degrees)
    n = 12*d+1
    require(total == n*(n-1), "ordered edge total")
    print("Expanded vertices", n, "ordered incidences", total, "degree per colour", d)


def main():
    q = from_tex()
    reference = [[(i+j)%11 if i<11 and j<11 else 2*min(i,j)%11
                  for i in range(12)] for j in range(12)]
    require(labelled(reference)[11] > 0, "positive comparison")
    counts = labelled(q)
    require(counts == [48 * v for v in (0,0,0,0,10,28,68,692,4026,6120,2916,0)],
            "labelled distribution")
    print("Counts for the 665280 injections", counts)
    expand(q)


if __name__ == "__main__":
    main()
