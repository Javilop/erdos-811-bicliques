"""Tests of internal degree repairs and the rational comparisons in Theorem alllarge."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt, factorial
from random import Random

rng = Random(811)
def edge(x,y):
    assert x!=y
    return (x,y) if x<y else (y,x)

def construct(m,t,delta):
    eps = 1-m%2
    d = 3*t+delta
    assert (m*d+1)*d%2==0
    H = t+m*delta+eps
    G = {(p,i):t for p in range(m-1) for i in range(3)}
    star = m-1
    G.update({(star,i):t for i in range(2)})
    if not eps:G['w']=1
    assert H+sum(G.values())==m*d+1
    base = {x:(x[0] if x!='w' else star) for x in G}
    # External correction counters sorted by group and index.
    ext = {x:[Counter()for _ in range(G[x])] for x in G}
    ctr = [Counter() for _ in range(H)]
    fixed = [dict() for _ in range(H)]
    def change(h,x,j,c):
        assert (x,j)not in fixed[h]and x in G and 0<=j<G[x]
        p=base[x]
        assert c!=p
        fixed[h][x,j]=c
        ext[x][j][c]+=1;ext[x][j][p]-=1
        ctr[h][p]-=1;ctr[h][c]+=1
    fresh=0
    for p,c in combinations(range(m),2):
        for i in range(2 if c==star else 3):
            for _ in range(delta):
                for j in range(t):
                    change(fresh,(p,i),j,c)
                    change(fresh,(c,i),j,p)
                fresh+=1
    if not eps:
        for p in range(m-1):
            for _ in range(delta):
                change(fresh,'w',0,p)
                change(fresh,(p,2),0,star);fresh+=1
    active=fresh
    J={};special={}
    for p in range(m-1):
        spare=[]
        for i in range(3):
            group=(p,i)
            for _ in range(eps+(delta if i==2 else 0)):
                req=[(group,j)for j in range(int(not eps and i==2),t)]
                if len(req)%2:spare.append(req.pop())
                loc=isqrt(t)+3
                for a,b in combinations(range(fresh,fresh+loc),2):
                    if not req:break
                    J[a,b]=p
                    change(a,*req.pop(),star)
                    change(b,*req.pop(),star)
                assert not req
                fresh+=loc
        while len(spare)>1:
            J[fresh,fresh+1]=p
            change(fresh,*spare.pop(),star)
            change(fresh+1,*spare.pop(),star);fresh+=2
        if spare:
            special[p]=fresh
            change(fresh,*spare.pop(),star);fresh+=1
    assert fresh<=H
    assert bool(special)==bool(((delta+3*eps)*t-(1-eps)*delta)%2)
    for x in G:
        for changes in ext[x]:
            for c in range(m):
                start=3*t-eps*(c==star)+(m*delta+eps)*(base[x]==c)
                assert start+changes[c]==d
    # Exhaustively test all subsets of the classes whose nominal
    # colour is changed by a particular centre.
    for h in range(fresh):
        changes={(base[x],c)for(x,j),c in fixed[h].items()}
        assert len(changes)<=2
        if len(changes)==2:
            (a,b),(u,v)=tuple(changes)
            assert (b,a)==(u,v)
    del ext
    forbidden=set(J)|set(combinations(range(active),2))
    # Build the residual factors independently, then perform the switches.
    R=[set()for _ in range(H)]
    C=[set()for _ in range(m-1)]
    def add(c,x,y):
        assert x!=y and y not in R[x] and edge(x,y)not in forbidden
        C[c].add(edge(x,y));R[x].add(y);R[y].add(x)
    for c in range(m-1):
        if not delta:continue
        L=list(range(H))
        for attempt in range(2):
            rng.shuffle(L)
            if delta==1:
                if c in special:
                    i=L.index(special[c]);L[i],L[1]=L[1],L[i]
                    pairs=[(L[0],L[1]),(L[1],L[2])]+list(zip(L[3::2],L[4::2]))
                else:pairs=list(zip(L[::2],L[1::2]))
            else:pairs=list(zip(L,L[1:]+L[:1]))
            if all(y not in R[x]and edge(x,y)not in forbidden for x,y in pairs):break
            # Initial factors may overlap. The following greedy construction
            # below does not depend on getting lucky in a dense exclusion.
            if attempt==1:break
        pool=Counter(edge(x,y)for x,y in pairs)
        work=[set()for _ in range(H)]
        for x,y in pairs:work[x].add(y);work[y].add(x)
        for x,y in pairs:
            if edge(x,y)not in pool:continue
            if y not in R[x]and edge(x,y)not in forbidden:continue
            for u,v in pool:
                if u in (x,y)or v in(x,y):continue
                if u in R[x]or v in R[y] or u in work[x]or v in work[y]:continue
                if edge(x,u)in forbidden or edge(y,v)in forbidden:continue
                break
            else:raise ArithmeticError('switch')
            del pool[edge(x,y)];del pool[edge(u,v)]
            pool[edge(x,u)]=pool[edge(y,v)]=1
            work[x].remove(y);work[y].remove(x);work[u].remove(v);work[v].remove(u)
            work[x].add(u);work[u].add(x);work[y].add(v);work[v].add(y)
        for x,y in pool:add(c,x,y)
    def in_cycle(x,y):
        return any((R[u]&R[y])-{x} for u in R[x] if u!=y)
    num=0
    for c in range(m-1):
        for x,y in list(C[c]):
            if edge(x,y)not in C[c]or not in_cycle(x,y):continue
            ball={x,y}
            for j in range(4):ball.update(v for u in tuple(ball)for v in R[u])
            u,v=next((z,w)for z,w in C[c] if z not in ball and w not in ball
                     and edge(x,z)not in forbidden and edge(y,w)not in forbidden)
            for j,k in ((x,y),(u,v)):
                C[c].remove(edge(j,k));R[j].remove(k);R[k].remove(j)
            add(c,x,u);add(c,y,v)
            num+=1
    assert not any(in_cycle(x,y) for col in C for x,y in col)
    for c,pairs in list(enumerate(C))+[(None,J)]:
        for x,y in pairs:
            col=c if c is not None else J[x,y]
            for z in (x,y):ctr[z][col]+=1;ctr[z][star]-=1
    for row in ctr:
        for c in range(m):
            assert 3*t+row[c]+m*delta*(c==star)==d
    print('m',m,'t',t,'delta',delta,'odd repairs',len(special),'C4 switches',num,flush=True)

if __name__=='__main__':
    for m in (5,6):
        for delta in range(3):
            for parity in ([0,1]if m%2 else [delta%2]):
                construct(m,(5000 if delta==2 else 1100)+parity,delta)
    starts=[79,37,25,20,17,15,13,12]
    bounds=[704,698,716,237,110,62,305,208]
    for a,b,numer in zip(range(5,13),starts,bounds):
        m=a*b
        val=Q(m*m*3**m*comb(3*m,a)*a**b*comb(3*b,b),4*comb(3*m,m))
        print("rough comparison",a,b,numer,flush=True)
        assert val<Q(numer,1000)
    for a,b,r in [(5,79,Q(67,10)),(6,37,Q(13,2))]:
        assert (1+Q(3,3*b-1))**(a+2)*a*Q(27,4)*(3/r)**a<1
    assert 4*7*Q(27,4)*Q(6,13)**7<1
    z=Q(27,20)
    assert sum(z**i/factorial(i) for i in range(9))+z**9/factorial(9)/(1-z/10)<4
    for t,bound in [(36,Q(13,2)),(395,Q(67,10))]:
        assert Q(comb(3*t+3,t+1),comb(3*t,t))>bound
    print('Endpoint comparisons OK')
