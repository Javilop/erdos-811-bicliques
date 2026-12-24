#!/usr/bin/env python3
"""Exercise the incidence construction, including nonconstant auxiliary degrees."""
from itertools import combinations, islice
from pathlib import Path
import re


def require(test, label):
    if not test:
        raise ValueError(label)


def matrix():
    text = Path(__file__).with_name("Twos.lean").read_text(encoding="utf-8")
    rows = {int(i): int(h, 16) for i, h in re.findall(
        r"^  \| (\d+) => 0x([a-f0-9]{12})$", text, re.M)}
    return [[(rows[i] >> (4*j)) & 15 for j in range(12)] for i in range(12)]


def plan(d):
    s = (d+1)//11
    require(d % 2 == 0, "odd degree")
    require(d <= s*(s-1), "insufficient pairs")
    edges = list(islice(combinations(range(s), 2), d//2))
    arcs = edges + [(b, a) for a, b in edges]
    require(len(set(arcs)) == d, "incidence count")
    return s, edges, arcs


def expand(d, perturb=False):
    s, edges, arcs = plan(d)
    m = matrix()
    stars = set(arcs)
    out = [a for a, _ in arcs]
    if perturb:
        out[0] = (out[0]+1) % s
    degrees = [out.count(v) for v in range(s)]
    require(min(degrees) < max(degrees), "expected nonconstant degrees")
    n = 12*d+1

    def colour(i, a, j, b):
        if i == 11:
            if j != 11:
                return 11 if a == j*s+out[b] else m[j][11]
            x, u = divmod(a, s)
            y, v = divmod(b, s)
            return m[11][x] if x == y and x < 11 and (u, v) in stars else 11
        if j == 11 and b == i*s+out[a]:
            return 11
        return m[i][j]

    incidences = 0
    for i in range(12):
        for a in range(d + (i == 11)):
            count = [0]*12
            for j in range(12):
                ordinary = set()
                for b in range(d + (j == 11)):
                    if (i, a) == (j, b):
                        continue
                    col = colour(i, a, j, b)
                    require(col == colour(j, b, i, a), "asymmetry")
                    count[col] += 1
                    if col != 11:
                        ordinary.add(col)
                require(len(ordinary) <= 1, "two ordinary colours")
            require(count == [d]*12, "degree defect")
            incidences += sum(count)
    require(incidences == n*(n-1), "edge count")
    print(f"d={d} s={s} n={n} unordered auxiliary edges={len(edges)} "
          f"auxiliary degrees={sorted(set(degrees))} ordered incidences={incidences}")


def main():
    for d, reason in [(140, "insufficient pairs"), (143, "odd degree")]:
        try:
            plan(d)
        except ValueError as exc:
            require(str(exc) == reason, "unexpected rejection")
        else:
            raise RuntimeError("incorrectly accepted plan")
    expand(142)
    expand(154)
    expand(158)
    try:
        expand(142, perturb=True)
    except ValueError as exc:
        require(str(exc) == "degree defect", "wrong reason for perturbation failure")
    else:
        raise RuntimeError("misdirected incidence was accepted")
    print("Rejected a misdirected incidence by its degree defect.")


if __name__ == "__main__":
    main()
