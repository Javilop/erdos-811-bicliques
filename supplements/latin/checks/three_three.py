"""Independent finite checks of the binary sum obstruction and example orders."""
from collections import Counter
from itertools import combinations_with_replacement as multisets, combinations


def check(ok):
    if not ok:
        raise ArithmeticError("failed three-by-three check")


def run():
    triples = list(multisets(range(8),3))
    dist = Counter(len({x^y for x in A for y in B}) for A in triples for B in triples)
    check(sum(dist.values())==14400 and max(dist)==7)
    print("Distinct sums and counts", sorted(dist.items()))
    for d in [7,23,39]:
        h=(9*d+1)//8
        X=list(range(8*h))
        check(h>d and h%2==0 and 8*h==9*d+1)
        def colour(a,b):
            x,i=divmod(a,h)
            y,j=divmod(b,h)
            if x!=y:
                if x>y:
                    x,y,i,j=y,x,j,i
                shift=(j-i)%h
            elif max(i,j)==h-1:
                shift=min(i,j)
            else:
                shift=((i+j)*(h//2))%(h-1)
            return x^y if shift<d else 8
        def cyclic(a,b):
            x,i=divmod(a,h)
            y,j=divmod(b,h)
            return x^y if min(abs(i-j),h-abs(i-j))>(d-7)//16 else 8
        for a,b in combinations(X,2):
            c=cyclic(a,b)
            check(c==cyclic(b,a) and c in (8,a//h^b//h))
            c=colour(a,b)
            check(c==colour(b,a) and c in (8,a//h^b//h))
        for a in X:
            check(Counter(cyclic(a,b) for b in X if b!=a)=={c:d for c in range(9)})
            check(Counter(colour(a,b) for b in X if b!=a)=={c:d for c in range(9)})
        print("Verified",len(X),"vertices, degree",d)


if __name__=="__main__":
    run()
