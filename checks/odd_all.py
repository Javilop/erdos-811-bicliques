"""Finite rational checks for every admissible large order, odd ab.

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
    q = 3*m
    P = Q(3**m, comb(q, m))
    c1 = Q(2*m+1, 3)
    c2 = Q(comb(2*m+2, 2), 9)

    @lru_cache(None)
    def E(i, j):
        return wb.estimate(min(i, j), max(i, j), q)

    def single(a, l, k):
        return Q(q-k+1,q)*E(l,k-1) + Q((a-1)*k,q)*E(l,k)

    def two(a, l, k, t):
        p = q-k+2
        diff = (p*p*E(l,k-2) + (l+a-2)*p*(k-1)*E(l,k-1)
                + (l-1)*(a-1)*k*(k-1)*E(l,k))
        same = (l+a-2)*(p-1)*E(l,k-1) + (l-1)*(a-2)*k*E(l,k)
        return Q(diff+same,q*q)+Q(l*t,q)*single(a,l,k)

    def part(a, b, s, t):
        l = a-s
        k = b-t
        one = single(a,l,k)+single(b,k,l)
        return E(l,k)+c1*one+c2*two(a,l,k,t)

    return P*sum(min(part(a,b,s,t),part(b,a,t,s))
                 for s,t in ((0,0),(1,0),(0,1)))


def main():
    wb.GRID = 10000
    wb.tables.cache_clear()
    wb.coefficient.cache_clear()
    wb.estimate.cache_clear()
    total = 0
    for a, first, last in [(5,47,77),(7,19,23),(9,13,15),(11,11,11)]:
        row = []
        for b in range(first, last+1, 2):
            z = bound(a,b)
            wb.check(0 < z < 1)
            upper = wb.ceil_div(10000*z.numerator,z.denominator)
            print("a=%d b=%d upper %d/10000" % (a,b,upper), flush=True)
            row.append(upper)
        total += len(row)
        print("a=%d count=%d max %d/10000" % (a,len(row),max(row)), flush=True)
    wb.check(total == 22)
    print("All",total,"odd comparisons passed")


if __name__ == "__main__":
    main()
