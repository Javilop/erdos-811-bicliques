"""Check the 18-letter one-factorization and all 153 row pairs."""
from collections import Counter
from itertools import combinations
from pathlib import Path


def check(ok):
    if not ok:
        raise ArithmeticError("failed finite check")


def run():
    data = Path(__file__).with_name("two-nine.txt").read_text().splitlines()
    L = [list(map(int, row.split())) for row in data]
    X = set(range(18))
    check(len(L) == 18)
    for x in X:
        check(len(L[x]) == 18 and set(L[x]) == X and L[x][x] == 17)
    check(all(L[x][y] == L[y][x] for x in X for y in X))

    types = Counter()
    for x,y in combinations(range(18), 2):
        f = {L[x][z]: L[y][z] for z in X-{x,y}}
        check(set(f) == set(f.values()) == X-{17,L[x][y]})
        left = set(f)
        lengths = []
        while left:
            start = min(left)
            v = start
            length = 0
            while v in left:
                left.remove(v)
                length += 1
                v = f[v]
            check(v == start)
            lengths.append(length)
        check(sum(d % 2 for d in lengths) >= 2)
        types[tuple(sorted(lengths))] += 1
    check(sum(types.values()) == 153)
    least_odd = Counter()
    for shape,count in types.items():
        least_odd[min(d for d in shape if d % 2)] += count
    check(least_odd == {3:114, 5:27, 7:12})
    print("Shortest odd cycles", sorted(least_odd.items()))
    for shape,count in sorted(types.items()):
        print(shape,count)
    print("All 153 row pairs passed")


if __name__ == "__main__":
    run()
