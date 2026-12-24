"""Build the common vertices, the repair graphs and sample full colourings."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from four_five import T, ROWS, S, H, check

LAST = 19
ORD = [i for i in S if i != H]


def label(x):
    if x == H:
        return None
    if x == LAST:
        return (None, 0)
    return (x//3 % 3, pow(-1, x//9) * 4**(x%3) % 7)


def field(p,q):
    if p == q:
        return None
    if p is None or q is None:
        return q if p is None else p
    i,u = p
    j,v = q
    if u and v and i != j:
        return ((-i-j)%3, -2*pow(u*v, -1, 7)%7)
    w = (u+v)*4 % 7
    return ((i if u else j) if w else None, w)


def field_model():
    check(Path(__file__).with_name("twenty.txt").read_text().splitlines() == ROWS)
    check(len(set(map(label,S))) == 20)
    check(all(field(label(i),label(j)) == label(T[i][j]) for i in S for j in S))
    check(all(T[H][i] == i for i in S))
    print("All 400 entries agree with the model over the field of seven elements.")


def linked(i,j):
    return LAST in (i,j) or i//3 == j//3 or i%9 == j%9


def graph(d):
    check(d >= 80 and d % 2 == 0)
    k,r = divmod(d-80,6)
    b = 80+r
    size = [4,4,4 if b == 84 else 3]
    E = {c:[] for c in ORD}
    def add(c,es):
        E[c].extend(tuple(sorted(e)) for e in es)
    it = iter(range(d+1))
    blocks = []
    for j in range(3):
        cores = [[next(it) for _ in range(8+k)] for _ in range(2)]
        blocks.append(cores[0])
        inner = [iter(combinations(W[:8],2)) for W in cores]
        for i in range(3):
            bridge = [next(it) for _ in range(size[i])]
            shared = iter(combinations(bridge,2))
            for a,U in enumerate(cores):
                c = 9*a+3*j+i
                add(c,product(U[:8],bridge))
                count = 3 if len(bridge) == 4 else 1+a
                add(c,[next(shared) for _ in range(count)])
                add(c,[next(inner[a]) for _ in range(b//2-len(E[c]))])
                add(c,product(U[8:],bridge[:3]))
    add(LAST,list(product(blocks[0][:8],blocks[1][:8]))[:b//2])
    for p in range(8,8+k):
        add(LAST,combinations([U[p] for U in blocks],2))
    return E


def audit(d,E):
    check(set(E) == set(ORD))
    support = [set() for _ in range(d+1)]
    used = set()
    for c,edges in E.items():
        check(len(edges) == d//2)
        for a,b in edges:
            check(0 <= a < b <= d and (a,b) not in used)
            used.add((a,b))
            support[a].add(c)
            support[b].add(c)
    for x in support:
        check(len(x-{LAST}) <= 3)
        check(all(linked(i,j) for i,j in combinations(x,2)))


def explicit(d):
    E = graph(d)
    audit(d,E)
    # The first d+1 vertices have type H. The others have types ORD in order.
    typ = [H]*(d+1)+[c for c in ORD for _ in range(d)]
    n = len(typ)
    check(n == 20*d+1)
    blocks = [bytes([T[i][H]])*(d+1)+b''.join(bytes([T[i][j]])*d for j in ORD)
              for i in S]
    graph_rows = [bytearray(blocks[c]) for c in typ]
    for g,c in enumerate(ORD):
        for k,(u,v) in enumerate(E[c]):
            graph_rows[u][v] = graph_rows[v][u] = c
            for z,p in enumerate((u,v)):
                x = d+1+g*d+2*k+z
                check(typ[x] == c and graph_rows[x][p] == c)
                graph_rows[x][p] = graph_rows[p][x] = H
    target = Counter({c:d for c in S})
    for i,row in enumerate(graph_rows):
        check(row[i] == H)
        check(Counter(row[:i]+row[i+1:]) == target)
    check(all(row == bytes(col) for row,col in zip(graph_rows,zip(*graph_rows))))
    print(f"d = {d}, all degrees and symmetry checked on {n} vertices.")


if __name__ == "__main__":
    field_model()
    for d in range(80,402,2):
        audit(d,graph(d))
    for d in (80,82,84,86,88,90):
        explicit(d)
