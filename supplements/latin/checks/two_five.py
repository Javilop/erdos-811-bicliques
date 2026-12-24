#!/usr/bin/env python3
"""Check the nine labels, the two-row obstruction and three sample orders."""
from collections import Counter
from itertools import combinations_with_replacement, combinations

def check(ok):
    if not ok:
        raise ArithmeticError("failed ternary check")

def label(x,y):
    return 3*((x//3+y//3)%3)+(x+y)%3

def run():
    y = range(9)
    for x in y:
        check(sorted(label(x,v) for v in y) == list(y))
        check(all(label(x,v)==label(v,x) for v in y))
    dist=Counter()
    for x,u in combinations_with_replacement(y,2):
        for cols in combinations_with_replacement(y,5):
            dist[len({label(a,b) for a in (x,u) for b in cols})]+=1
    print("Distinct sums and counts",sorted(dist.items()))
    check(sum(dist.values())==45*1287 and max(dist)==8)
    for t in (0,1,2):
        d=18*t+8
        h=20*t+9
        X=range(9*h)
        check(9*h==10*d+1 and h==d+2*t+1)
        def colour(a,b):
            x,i=divmod(a,h)
            y,j=divmod(b,h)
            return label(x,y) if t < (j-i)%h < h-t else 9
        for a,b in combinations(X,2):
            c=colour(a,b)
            check(c==colour(b,a) and c in (9,label(a//h,b//h)))
        for a in X:
            check(Counter(colour(a,b) for b in X if b!=a)=={c:d for c in range(10)})
        print("Verified",len(X),"vertices, degree",d)
if __name__=="__main__":
    run()
