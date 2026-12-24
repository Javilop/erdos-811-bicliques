"""Finite rational checks for every admissible large order, even ab.

Use a fresh interpreter with wide_bounds.py on the module search path.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb

from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import wide_bounds as wb


def bound(a, b):
    m = a*b
    q = 2*m-1
    c = Q(m+1, 2)
    P = Q(2**m, comb(2*m, m))

    @lru_cache(None)
    def E(i, j):
        return wb.estimate(min(i, j), max(i, j), q)

    def marked(l, k):
        return E(l, k-1) + Q((l-1)*k, q)*E(l, k)

    def infinity(l, k):
        distinct = Q(q-l*k, q)*(1+Q(2*(m-1), q))*E(l, k)
        repeated = Q(3, q)*E(l, k) + 2*E(l, k-1)
        shared = (1+(c-1)/q)*marked(l, k)
        return distinct + repeated + shared

    finite = c*E(a,b)/q + Q(1,2)*E(a,b-1) + c*marked(a,b)/q
    return P*(finite + infinity(a,b-1) + infinity(b,a-1) + E(a-1,b-1))


def main():
    wb.GRID = 10000
    wb.tables.cache_clear()
    wb.coefficient.cache_clear()
    wb.estimate.cache_clear()
    total = 0
    for a, first, last in [(5,38,78),(6,21,36),(7,15,24),(8,13,19),
                            (9,11,16),(10,11,14),(11,11,12)]:
        row = []
        for b in range(first, last+1):
            if a*b % 2:
                continue
            z = bound(a, b)
            wb.check(0 < z < 1)
            upper = wb.ceil_div(10000*z.numerator, z.denominator)
            print("a=%d b=%d upper %d/10000" % (a,b,upper), flush=True)
            row.append(upper)
        total += len(row)
        print("a=%d count=%d max %d/10000" % (a,len(row),max(row)), flush=True)
    wb.check(total == 57)
    print("All", total, "even comparisons passed")


if __name__ == "__main__":
    main()
