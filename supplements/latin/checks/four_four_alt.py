"""Verify the obstruction after independent translations on the three row blocks."""
from itertools import combinations,product
from collections import Counter


def check(ok):
    if not ok:
        raise ArithmeticError("failed reduced check")


def run():
    X=list(product(range(3),range(5)))
    def label(a,b):
        i,x=a
        j,y=b
        k=(-i-j)%3
        return k,((x+y)*3 if i==j else int(k==0)-x-y)%5
    def shift(a,t,extra):
        i,x=a
        return i,(x+t[i]+extra)%5
    def norm(A):
        t=tuple(next((-x for j,x in A if i==j),0)%5 for i in range(3))
        return tuple(sorted(shift(a,t,0) for a in A))
    for a in X:
        check({label(a,b) for b in X}==set(X))
        for b in X:
            check(label(a,b)==label(b,a))
    for t in product(range(5),repeat=3):
        s=sum(t)%5
        for a,b in product(X,repeat=2):
            check(label(shift(a,t,0),shift(b,t,s))==shift(label(a,b),t,3*s))
    sides=list(combinations(X,4))
    reduced={norm(A) for A in sides}
    hist=Counter()
    for A in reduced:
        cols={b:frozenset(label(a,b) for a in A) for b in X}
        for B in sides:
            hist[len(frozenset().union(*(cols[b] for b in B)))]+=1
    print(len(reduced),"row sets",sum(hist.values()),"rectangles",sorted(hist.items()))
    check(max(hist)==14 and sum(hist.values())==1365*len(reduced))


if __name__=="__main__":
    run()
