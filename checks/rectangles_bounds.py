"""Prove the intermediate and tail bounds in rectangles.tex by exact arithmetic."""
from fractions import Fraction as F
from math import comb, factorial, gcd
from pathlib import Path


def require(condition):
    if not condition:
        raise ArithmeticError("failed comparison")


def ceil_div(x, y):
    return -(-x // y)


def upward(x, denominator):
    return F(ceil_div(x.numerator * denominator, x.denominator), denominator)


def exp_upper(x):
    require(0 < x < 1)
    # From the eighth term on, consecutive Taylor terms have ratio <= x/9.
    partial = sum(x**j / factorial(j) for j in range(8))
    return upward(partial + x**8 / (factorial(8)*(1 - x/9)), 10**12)


# For a row set of size a and degree d, take the indicated numerator in
# order d=4,6,...,a(a-1), subtracting 8 per omitted column.
TUNING = {4: (84, 100, 116, 132, 158),
          5: (84, 100, 116, 130, 142, 154, 172, 192, 218)}
GRID = 50000


def integral_table(a, d):
    # Coefficients scaled by a! to keep the arithmetic integral.
    coefficients = [0, factorial(a)]
    for j in range(1, a):
        bound = max(0, min(d - a - j + 2, (a-j)**2 - max(0, a-2*j)))
        require(coefficients[j] * bound % (j+1) == 0)
        coefficients.append(coefficients[j] * bound // (j+1))

    # Polynomials H and L evaluated at i/GRID, scaled by a! * GRID**(a-1).
    coeff = [(j, coefficients[j]*GRID**(a-j)) for j in range(a, 0, -1)]

    def values(i):
        h = ell = 0
        for j, v in coeff:
            h, ell = h*i + v, ell*i + j*v
        return h, ell

    tuning = TUNING[a][(d-4)//2]
    targets = {(tuning-8*j)*GRID//1000: j for j in range(3)}
    result = {}
    total = 0
    h, ell = values(0)
    for i in range(max(targets)):
        h_next, ell_next = values(i+1)
        # Upper numerator at the right endpoint, lower denominator at
        # the left endpoint. The factor 1/GRID for length is included.
        denominator = (GRID+i)*ell + d*i*h
        total += ceil_div(10**15 * ell_next, denominator)
        h, ell = h_next, ell_next
        if i+1 in targets:
            result[targets[i+1]] = F(i+1, GRID), exp_upper(F(total, 10**15))
    require(len(result) == 3)
    return result


def independent(a, q, k, tuning):
    y, upper = tuning
    factor = add = F(1)
    for j in range(1, 9):
        add *= (k-j+1) / (y * (q-a*(k-j)))
        factor += add
    den = y**k * factor
    return ceil_div(upper.numerator**q * den.denominator,
                    upper.denominator**q * den.numerator)


def sum_of_degrees(q, a):
    # For one nonzero difference, its step cycles are odd. Subsets
    # missing this difference are precisely independent sets of their
    # disjoint union. Count using the ordinary cycle polynomial.
    answer = 0
    by_order = {}
    for step in range(1, q):
        size = q // gcd(step, q)
        if size not in by_order:
            polynomial = [size*comb(size-j, j)//(size-j)
                          for j in range(min(size//2, a)+1)]
            counts = [1] + [0]*a
            for _ in range(q//size):
                counts = [sum(counts[k-j]*v for j, v in enumerate(polynomial)
                              if j <= k) for k in range(a+1)]
            by_order[size] = comb(q, a) - counts[a]
        answer += by_order[size]
    return answer


def intermediate(b, degrees, tools):
    m = 5*b
    n = 3*m
    q = n-1+b%2
    P = F(3**m, comb(n, m))
    h = {4: degrees[:5], 5: degrees[5:]}
    sums = {}
    for a in (4, 5):
        require(sum(h[a]) == comb(q, a))
        require(sum((4+2*i)*t for i, t in enumerate(h[a])) == sum_of_degrees(q, a))
        for j in range(3):
            sums[a, j] = sum(count*independent(a, q, b-j, tools[a, 4+2*i][j])
                             for i, count in enumerate(h[a]) if count)

    def W(j):
        return sums[5, j] + sums[5, j+1] + sums[4, j]

    upper = P*W(0)
    if b % 2 == 0:
        upper += 5*P*(2*m+1)*W(1)/3
        upper += P*(5*sums[5, 1] + b*sums[4, 0])
    return upper


def base(b):
    return comb(15*b, 5) * 5**b * comb(3*b, b) * F(3**(5*b), comb(15*b, 5*b))


def check_tail():
    t = 280
    require(F(3*(3*t+1)*(3*t+2), 2*(t+1)*(2*t+1)) > F(67, 10))
    require(F(851,836)**5 * F(57,56) * 5*3**5 * F(27,4) / F(67,10)**5 < F(7,10))
    require(base(56)*(F(16,15)+F(5,836)) < F(4,5))
    require(base(65)*F(666,9) < F(91,100))
    print("Both ratio tests and starting inequalities passed")


def main():
    check_tail()
    tools = {(a, d): integral_table(a, d)
             for a in (4, 5) for d in range(4, a*(a-1)+1, 2)}
    expected = sorted(set(range(31, 56, 2)) | set(range(38, 65, 2)))
    lines = Path(__file__).with_name("rectangles_degrees.txt").read_text().splitlines()
    require(len(lines) == len(expected) == 27)
    for b, line in zip(expected, lines):
        index, *counts = map(int, line.split())
        require(index == b and len(counts) == 14 and min(counts) >= 0)
        upper = intermediate(b, counts, tools)
        print(f"b={b} bound rounded up to 1/10000: {upward(upper, 10000)}")
        require(0 < upper < F(679 if b%2 else 748, 1000))
    finite = set(range(5, 30, 2)) | set(range(6, 37, 2))
    require(len(finite) == 29)
    require(finite | set(expected) | set(range(57, 65, 2)) == set(range(5, 65)))
    print("All intermediate cases accounted for")


if __name__ == "__main__":
    main()
