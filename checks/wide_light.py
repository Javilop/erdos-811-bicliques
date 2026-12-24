"""Factorization, orbit counts and independent right-side checks."""
from pathlib import Path
from math import gcd,comb
from random import Random
from fractions import Fraction
from itertools import product
from functools import reduce
from operator import xor
from collections import Counter

def orbit(q,u,a):
    order=[1]
    while u*order[-1]%q!=1:
        order.append(u*order[-1]%q)
    divisors=Counter(gcd(i,q)for i in range(q))
    S=[0]*(a+1)
    for multiplier in order:
        for delta,mul in divisors.items():
            C=[0]*(a+1)
            M=[1]+[0]*a
            scale=0
            power=1
            for j in range(1,a+1):
                scale+=power
                power*=multiplier
                g=gcd(power-1,q)
                fixed=g if (delta*scale)%g==0 else 0
                t=fixed-sum(i*C[i]for i in range(1,j)if j%i==0)
                assert t>=0 and t%j==0
                C[j]=t//j
                M=[sum(comb(C[j],l)*M[r-j*l]for l in range(1+r//j))for r in range(a+1)]
            for i,v in enumerate(M):
                S[i]+=mul*v
    d=q*len(order)
    assert S[a]%d==S[a-1]%d==0
    return S[a]//d,S[a-1]//d

def rhs_check(q,L):
    assert q==89
    rng=Random(620)
    count=0
    for _ in range(100):
        for inf in [False,True]:
            A=rng.sample(range(89),9-int(inf))+([89]if inf else [])
            outside=sorted(set(range(89))-set(A))
            finite=sum(1<<x for x in outside)
            target=(1<<89)-1
            cases=(list(range(90,99))+outside if inf else list(range(27)))
            rhs=[sum(1<<x for x in cases)]*q
            if inf:
                for x in outside:rhs[x]^=1<<x
            else:
                for i,x in enumerate(A):
                    rhs[x]^=((1<<27)-(1<<9))^(1<<(18+i))
            for i,x in enumerate(A):
                for j,y in enumerate(A[:i]):
                    coeff=(1<<i)+(1<<j)
                    rhs[L(x,y)]^=coeff<<90 if inf else coeff*513
            def col(y):
                return reduce(xor,(1<<L(x,y) for x in A if x!=y),0)
            for i in cases:
                got=sum((r>>i&1)<<j for j,r in enumerate(rhs))
                if inf:
                    need=target^(col(A[i-90]) if i>=90 else 1<<i)
                elif i<18:
                    need=target^col(A[i%9])^(col(89) if i>=9 else 0)
                else:
                    need=target^col(89)^(1<<A[i-18])
                assert got==need
                count+=1
    print('Independent reconstructed targets',count)

if __name__ == "__main__":
    p=Path(__file__).with_name("wide_starters.txt")
    rows=p.read_text().splitlines()
    assert [tuple(map(int,r.split()[:2]))for r in rows]==[(a,b)for a,k in enumerate([20,14,12,10],6)for b in range(a+1,k+1)]
    total=0
    for row in rows:
        a,b,u,*s=map(int,row.split())
        q=a*b-1+a*b%2
        assert len(s)==q//2 and gcd(q,u)==1
        assert sorted(s+[(x+i+1)%q for i,x in enumerate(s)])==list(range(1,q))
        base=[None]*q
        for i,x in enumerate(s,1):
            base[i]=(-x)%q
            base[q-i]=(-x-i)%q
        assert sorted(base[1:])==list(range(1,q))
        assert all((u*base[i]-base[u*i%q])%q==0 for i in range(1,q))
        n,m=orbit(q,u,a)
        print(a,b,n,m)
        total+=n+m
        if a==9:
            def L(x,y):
                if x==q:return y
                if y==q:return x
                return (x+base[(y-x)%q])%q
            rhs_check(q,L)
    print('Minimum distinct row lists by orbit count',total)

    def tail(a,b):
        M=a*b
        T=Fraction(3**M*comb(3*M,a)*a**b*comb(3*b,b),comb(3*M,M))
        return T*(Fraction(2*M+16,9)if(a,b)!=(11,11)else(1+Fraction(1,3*a)+Fraction(a,3*M-a+1)))
    for a,b in list(enumerate((31,22,17,15,13,12,12),6))+[(11,11)]:
        z=tail(a,b)
        assert z<1
        print('Tail',a,b,z.numerator*10000//z.denominator+1)
    for b in [7,8]:
        k=54;d=14*k;h=b*k+1
        assert 2*h>=d and 28*h-27==2*b*d+1 and d-1-26>=d//2
        if b==8:
            D=d//2
            dist=set()
            for j in range(27):
                pairs=[(j+u,j+D+(u+j)%D)for u in range(D)]
                assert set(sum((list(v)for v in pairs),[]))==set(range(j,j+d))
                assert j+d<=2*h
                new={v-u for u,v in pairs}
                assert new.isdisjoint(dist) and min(new)>0 and max(new)<h
                dist.update(new)
            assert h-1-len(dist)>=D and h-14>=D
        print('Small-side endpoint passed',b)
