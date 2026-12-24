"""Second derivation of the 27 finite occupancy bounds by duality."""
from functools import lru_cache
from fractions import Fraction as F
from math import comb, prod, factorial, ceil
from collections import Counter

grid = 5000
scale = 10**13


def up(n, d):
    return (n+d-1)//d


@lru_cache(None)
def curves(l, d):
    # Direct powers, coarser integral grid and a longer Taylor expansion.
    coeff = []
    p = 1
    for j in range(1, l+1):
        if j > 1:
            k = j-1
            r = (l-k)**2-max(0, l-2*k)
            p *= max(0, min(r, d-l-k+2))
        coeff.append(p*factorial(l)//factorial(j)*grid**(l-j))
    out = []
    acc = 0
    cur = [coeff[0],coeff[0]]
    for x in range(1, 2*grid//5+1):
        h = f = 0
        power = 1
        for j,c in enumerate(coeff,1):
            h += c*power
            f += j*c*power
            power *= x
        den = (grid+x-1)*cur[1]+(x-1)*d*cur[0]
        acc += up(scale*f, den)
        cur = [h,f]
        if x%(grid//50)==0:
            z = F(acc, scale)
            assert z<=1
            exp = sum(z**i/factorial(i) for i in range(12))+F(13,12)*z**12/factorial(12)
            out.append((F(x,grid),F(ceil(scale*exp),scale)))
    return out


@lru_cache(None)
def terminal(l,k,q,d):
    best = up(prod(q-l*i for i in range(k)),factorial(k))
    for y,E in curves(l,d):
        low = 0
        for j in range(1+min(8,k)):
            low += y**(k-j)*F(factorial(k)//factorial(k-j),
                              prod(q-l*i for i in range(k-j,k)))
        best = min(best,ceil(E**q/low))
    return best


def dual(values,p,n):
    # min_{s>=0} [(p/n)s + max_z(v[z] - sz)], testing slopes
    # at intersections of the affine objectives.
    best = max(values)
    for i,x in enumerate(values):
        for j in range(i+1,len(values)):
            dy = values[j]-x
            if dy<=0: continue
            dx = j-i
            intercept = max(u*dx-h*dy for h,u in enumerate(values))
            best = min(best,up(n*intercept+p*dy, n*dx))
    return best


@lru_cache(None)
def total(l,k,q):
    states = {d:terminal(l,k,q,d) for d in range(l-1+(l-1)%2,l*(l-1)+1,2)}
    for t in range(l-1,0,-1):
        nxt = {}
        for d in range(t-1+(t-1)%2,t*(t-1)+1,2):
            vals = [states[i] for i in range(d+2*t,max(t,d)-1,-2)]
            nxt[d] = dual(vals, t*d-t*(t-1)//2, q-t)
        states = nxt
    return comb(q,l)*states[0]


def check(a,b):
    m = a*b
    n = 3*m
    q = n-1+(m&1)
    def S(off,j):
        return total(a-off,b-j,q)
    count = S(0,0)+S(0,1)+S(1,0)
    # Finite shared in finite rows. Finite shared with infinity row
    # has only a-1 possible choices, for consistency use a.
    if not m%2:
        count += a*(2*S(0,1)+S(0,2)+S(1,1)) + b*S(1,0)
        count += F(2*m+1,3)*S(1,1)
    value = count*F(3**m,comb(n,m))
    assert value<1
    return ceil(10000*value)


def Ftail(a,b):
    return F(comb(3*a*b,a)*a**b*comb(3*b,b)*3**(a*b),comb(3*a*b,a*b))


if __name__=='__main__':
    todo = [(6,21,31),(7,15,22),(8,13,17),(9,11,15),(10,11,13)]
    assert sum(hi-lo for a,lo,hi in todo)==27
    assert sum(lo-a-1 for a,lo,hi in todo)==26
    for a,lo,hi in todo+[(11,12,12),(12,12,12)]:
        tail = Ftail(a,hi)*F(2*a*hi+16,9)
        assert tail<1
        print('tail',a,hi,'upper /10000',ceil(10000*tail),flush=True)
    t = Ftail(11,11)*(1+F(1,33)+F(11,353))
    assert t<1
    print('odd (11,11) upper /10000',ceil(10000*t),flush=True)
    for a,lo,hi in todo:
        vals = [check(a,b) for b in range(lo,hi)]
        print('group',a,'upper /10000',vals,'max',max(vals),flush=True)
