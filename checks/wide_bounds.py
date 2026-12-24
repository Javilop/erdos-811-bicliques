"""Exact upper bounds for K_{a,b} with a >= 6. Only the standard library."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, prod

START = {6: 21, 7: 15, 8: 13, 9: 11, 10: 11}
TAIL = {6: 31, 7: 22, 8: 17, 9: 15, 10: 13, 11: 12, 12: 12}
DEN = 10**12
GRID = 50000


def check(ok):
    if not ok:
        raise ArithmeticError("failed rational comparison")


def ceil_div(x, y):
    return -(-x//y)


def crude(a, b):
    m = a*b
    c = comb(3*m, a)*a**b*comb(3*b, b)
    return Q(c*3**m, comb(3*m, m))


def check_tail():
    check(Q(3*(3*36+1)*(3*36+2), 2*(36+1)*(2*36+1)) > Q(13, 2))
    check(Q(95, 92)**7 < 2)
    check(2*6*Q(27, 4)*Q(6, 13)**6 < 1)
    check(4*7*Q(27, 4)*Q(6, 13)**7 < 1)
    check(24*12 < 2**12)
    check(crude(11, 11)*(1 + Q(1, 33) + Q(11, 353)) < 1)
    for a, b in TAIL.items():
        check(crude(a, b)*Q(2*a*b+16, 9) < 1)
    print("Rough estimates and both ratio tests passed")


@lru_cache(None)
def tables(a, d):
    # H and L with coefficients multiplied by a!. Evaluate the
    # polynomials at i/GRID, scaling both by GRID**(a-1).
    h = [0, factorial(a)]
    for j in range(1, a):
        bound = max(0, min(d-a-j+2, (a-j)**2-max(0, a-2*j)))
        check(h[j]*bound % (j+1) == 0)
        h.append(h[j]*bound//(j+1))
    terms = [(j, h[j]*GRID**(a-j)) for j in range(a, 0, -1)]

    def poly(i):
        u = v = 0
        for j, c in terms:
            u, v = u*i+c, v*i+j*c
        return u, v

    integral = 0
    u, v = poly(0)
    out = []
    step = GRID//100
    for i in range(40*step):
        un, vn = poly(i+1)
        integral += ceil_div(vn*10**15, (GRID+i)*v + i*d*u)
        u, v = un, vn
        if (i+1) % step:
            continue
        z = Q(integral, 10**15)
        check(0 < z < 1)
        exp = sum(z**j/factorial(j) for j in range(8)) + z**8/(factorial(8)*(1-z/9))
        out.append((Q(i+1, GRID), ceil_div(exp.numerator*DEN, exp.denominator)))
    return out


@lru_cache(None)
def coefficient(a, d, q, k):
    check(1 <= k and a*k <= q)
    answer = ceil_div(prod(q-a*j for j in range(k)), factorial(k))
    for y, exp in tables(a, d):
        tail = term = Q(1)
        for j in range(1, min(8, k)+1):
            term *= (k-j+1) / (y*(q-a*(k-j)))
            tail += term
        den = y**k * tail
        answer = min(answer, ceil_div(exp**q*den.denominator, DEN**q*den.numerator))
    return answer


@lru_cache(None)
def estimate(a, k, q):
    @lru_cache(None)
    def remaining(j, d):
        if j == a:
            return coefficient(a, d, q, k)
        loss = j*(d-j+1)+comb(j, 2)
        n = q-j
        check(loss >= 0)
        vals = [remaining(j+1, d+2*(j-z)) for z in range(j+1)
                if d+2*(j-z) >= j]
        answer = 0
        for i, v in enumerate(vals):
            if n*i > loss:
                continue
            answer = max(answer, v)
            for h in range(i+1, len(vals)):
                if n*h >= loss:
                    numer = (n*h-loss)*v + (loss-n*i)*vals[h]
                    answer = max(answer, ceil_div(numer, n*(h-i)))
        return answer

    return comb(q, a)*remaining(1, 0)


def intermediate(a, b):
    m = a*b
    q = 3*m-1+m%2
    P = Q(3**m, comb(3*m, m))

    def s(i, j):
        return estimate(i, b-j, q)

    def w(j):
        return s(a,j) + s(a,j+1) + s(a-1,j)

    z = P*w(0)
    if not m%2:
        z += P*(a*w(1) + Q(2*m+1, 3)*s(a-1,1) + a*s(a,1) + b*s(a-1,0))
    return z


def main():
    check_tail()
    count = 0
    for a, first in START.items():
        for b in range(first, TAIL[a]):
            v = intermediate(a, b)
            upper = ceil_div(10000*v.numerator, v.denominator)
            print("a=%d b=%d upper %d/10000" % (a, b, upper), flush=True)
            check(v < 1)
            count += 1
    print("All", count, "intermediate comparisons passed")


if __name__ == "__main__":
    main()
