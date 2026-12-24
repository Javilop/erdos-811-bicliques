"""Reconstruct the table from TeX and count all eight-column choices.

Usage: python3 two_nine_alt.py [path/to/source.tex]
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys


def require(condition):
    if not condition:
        raise ValueError("failed reconstruction or finite check")


def run():
    source = (Path(sys.argv[1]) if len(sys.argv)>1
              else Path(__file__).resolve().parents[1] / "paper.tex")
    text = source.read_text().split(r"\label{cor:two-nine}", 1)[1]
    text = text.split(r"\begin{array}{r|*{18}{r}}", 1)[1]
    text = text.split(r"\end{array}", 1)[0].replace("-", "17")
    rows = [list(map(int, row.split("&"))) for row in text.split("\\\\")]
    require([row[0] for row in rows] == [0,1,2,9,10,11])
    P = [3,4,5,6,7,8,0,1,2,12,13,14,15,16,17,9,10,11]
    Q = [0,1,2,3,4,5,6,7,8,9,10,12,13,11,15,16,14,17]
    L = {}
    for i,*cols in rows:
        require(len(cols) == 18)
        for j,c in enumerate(cols):
            x,y = i,j
            for _ in range(3):
                require((x,y) not in L)
                L[x,y] = c
                x,y,c = P[x],P[y],Q[c]

    X = list(range(18))
    for x in X:
        require(L[x,x] == 17 and sorted(L[x,y] for y in X) == X)
        require(all(L[x,y] == L[y,x] for y in X))

    lines = Path(__file__).with_name("two-nine.txt").read_text().splitlines()
    require(len(lines) == 18)
    for x, row in enumerate(lines):
        require(list(map(int, row.split())) == [L[x,y] for y in X])
    print("All 324 entries agree between the TeX construction and data file")
    counts = Counter()
    for x,y in combinations(X, 2):
        pairs = [(1<<L[x,z]) | (1<<L[y,z]) for z in X if z not in (x,y)]
        for a,b,c,d,e,f,g,h in combinations(pairs,8):
            counts[(a|b|c|d|e|f|g|h).bit_count()] += 1
    require(sum(counts.values()) == 1969110)
    require(max(counts) == 15)
    print("Labels covered and number of choices", sorted(counts.items()))
    print("All 1969110 choices passed")


if __name__ == "__main__":
    run()
