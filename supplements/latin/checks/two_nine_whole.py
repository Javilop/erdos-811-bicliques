"""Every 2 by 9 rectangle misses at least one of the 17 ordinary symbols."""
from collections import Counter
from itertools import combinations
from pathlib import Path


def check(ok):
    if not ok:
        raise ArithmeticError("failed full rectangle check")


def run():
    data = Path(__file__).with_name("two-nine.txt").read_text().splitlines()
    square = [[int(x) for x in line.split()] for line in data]
    v = range(18)
    check(len(square) == 18 and all(sorted(row) == list(v) for row in square))
    for i in v:
        for j in v:
            check(square[i][j] == square[j][i] and (square[i][j] == 17) == (i == j))
    histogram = Counter()
    ordinary = (1 << 17) - 1
    for x, y in combinations(v, 2):
        weights = [(1 << a) | (1 << b) for a, b in zip(square[x], square[y])]
        for a,b,c,d,e,f,g,h,i in combinations(weights, 9):
            histogram[((a | b | c | d | e | f | g | h | i) & ordinary).bit_count()] += 1
    print("Ordinary symbols and counts", sorted(histogram.items()))
    check(max(histogram) <= 16 and sum(histogram.values()) == 153*48620)
    print("All", sum(histogram.values()), "rectangles passed")


if __name__ == "__main__":
    run()
