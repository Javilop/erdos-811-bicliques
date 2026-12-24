from itertools import combinations as choose, product
from collections import Counter
from rectangles import read_table, require
S=range(12)
D=3
L=read_table()
pairs=['01','12','47','5b','56','0b','29','78','68','49','3a']
M={frozenset(int(i,16) for i in a) for a in pairs}
H=[[L[i][j] for j in S if frozenset([i,j]) in M] for i in S]
for r in H:r.extend([3]*(2-len(r)))
zero=one=two=0
for I in choose(S,3):
    for J in choose(S,4):
        T=Counter(L[i][j] for i in I for j in J)
        if len(T)!=11 or D in T:continue
        for i,j in product(I,J):
            if T[L[i][j]]!=2 or frozenset([i,j]) not in M:continue
            require(not set(I)&set(J))
            F=[(x,y) for x,y in product(I,J) if x!=i and y!=j and frozenset([x,y]) in M]
            zero+=1
            one+=len(F)
            two+=sum(x!=a and y!=b for (x,y),(a,b) in choose(F,2))
print('ordinary',zero,one,two)
require((zero,one,two)==(220,200,30))
for k in (3,4):
    free=diag=matched=0
    for J in choose(S,k):
        for I in choose(S,12//k-1):
            T={L[i][j] for i,j in product(I,J)}
            if len(T)!=12-k:continue
            for colors in product(*(H[j] for j in J)):
                if len(set(colors))!=k:continue
                U=T|set(colors)
                if len(U)==12:
                    free+=1
                    diag+=bool(set(I)&set(J))
                elif len(U)==11 and D not in U and any(L[i][j]==c for i in I for j,c in zip(J,colors)):
                    matched+=1
    print('star',k,free,diag,matched)
    require((free,diag,matched)==((130,110,110) if k==3 else (160,120,90)))
