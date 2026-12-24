"""Independent expansion of the estimates for the even products."""
from fractions import Fraction as F
from math import comb, ceil
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import wide_dual as w

w.grid=15000
def evaluate(a,b):
    m=a*b
    q=2*m-1
    half=F(m+1,2)
    def count(s,t):
        x,y=sorted((s,t))
        return w.total(x,y,q)
    def share(s,t,price):
        return count(s,t-1)*price + count(s,t)*(s-1)*t*price/q
    # Finite, with the orbit divisor only on the unmarked part.
    disjoint=count(a,b)*half/q + F(count(a,b-1),2)
    both=count(a-1,b-1)
    result=disjoint+share(a,b,half/q)+both
    for s,t in [(a,b-1),(b,a-1)]:
        A=count(s,t)
        full=A*F(q-s*t,q)
        one_bad=full*F(2*(m-1),q)
        doubles=A*F(3,q)+2*count(s,t-1)
        marked=share(s,t,(q-1+half)/q)
        result+=full+one_bad+doubles+marked
    return result*2**m/comb(2*m,m)

if __name__=="__main__":
    count=0
    for a,(lo,hi) in enumerate([(38,78),(21,36),(15,24),(13,19),(11,16),(11,14),(11,12)],5):
        row=[]
        for b in range(lo,hi+1):
            if a*b%2==0:
                value=evaluate(a,b)
                row.append(ceil(10000*value))
                count+=1
                if not 0 < value < 1:
                    raise ArithmeticError((a,b,"failed upper bound"))
        print(a,len(row),max(row),flush=True)
    assert count==57
