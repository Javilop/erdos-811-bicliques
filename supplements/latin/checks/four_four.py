"""A direct check of the order-15 Latin square, its rectangles and two lifts."""
from collections import Counter
from itertools import combinations


def check(ok):
    if not ok:
        raise ArithmeticError("failed Latin-square check")


def label(x,y):
    i,u=divmod(x,5)
    j,v=divmod(y,5)
    k=(-i-j)%3
    c=3*(u+v) if i==j else (k==0)-u-v
    return 5*k+c%5


def run():
    X=range(15)
    L=[[label(x,y) for y in X] for x in X]
    check(all(sorted(row)==list(X) for row in L))
    check(all(L[x][y]==L[y][x] for x in X for y in X))
    hist=Counter()
    for S in combinations(X,4):
        masks=[sum(1<<L[x][y] for x in S) for y in X]
        for a,b,c,d in combinations(X,4):
            hist[(masks[a]|masks[b]|masks[c]|masks[d]).bit_count()]+=1
    check(sum(hist.values())==1863225 and max(hist)==14)
    print("Distinct labels and rectangle counts",sorted(hist.items()))
    for d in [14,44]:
        h=(16*d+1)//15
        check(h>d and 15*h==16*d+1)
        V=range(15*h)
        def colour(a,b):
            x,i=divmod(a,h)
            y,j=divmod(b,h)
            distance=min(abs(i-j),h-abs(i-j))
            return label(x,y) if 0<distance<=d//2 else 15
        for a,b in combinations(V,2):
            c=colour(a,b)
            check(c==colour(b,a) and c in (15,label(a//h,b//h)))
        for a in V:
            check(Counter(colour(a,b) for b in V if a!=b)=={i:d for i in range(16)})
        print("Verified",len(V),"vertices, degree",d)


if __name__=="__main__":
    run()
