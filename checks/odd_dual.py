"""Separate rational evaluation of the marked-column counts."""
from math import comb,ceil
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import wide_dual as w

w.grid=15000
def check(a,b):
    m=a*b
    q=3*m
    def E(l,k):
        return w.total(min(l,k),max(l,k),q)
    def one(a,l,k):
        can_add=k*E(l,k)
        either=(q-k+1)*E(l,k-1)
        return F(either-can_add+a*can_add,q)
    def both(a,b,l,k):
        p=q-k+2
        C=E(l,k)
        C1,C2=E(l,k-1),E(l,k-2)
        ordinary=p*p*C2
        one_free=p*(k-1)*C1
        two_free=k*(k-1)*C
        first=ordinary+(a+l-2)*one_free+(l-1)*(a-1)*two_free
        last=(a+l-2)*((p-1)*C1-k*C)+l*(a-1)*k*C
        return F(first+last,q*q)+(b-k)*F(l,q)*one(a,l,k)
    acc=0
    for l,k in [(a,b-1),(a-1,b),(a,b)]:
        acc+=E(l,k)+F(2*m+1,3)*(one(a,l,k)+one(b,k,l))
        acc+=F((m+1)*(2*m+1),9)*min(both(a,b,l,k),both(b,a,k,l))
    return acc*3**m/comb(q,m)

count=0
for a,low,high in [(5,47,77),(7,19,23),(9,13,15),(11,11,11)]:
    bounds=[check(a,b) for b in range(low,high+1,2)]
    if not (0<min(bounds)<=max(bounds)<1):
        raise ArithmeticError((a,[ceil(10000*v) for v in bounds]))
    print(a,len(bounds),ceil(10000*max(bounds)),flush=True)
    count+=len(bounds)
assert count==22
