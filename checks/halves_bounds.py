"""Rational bounds for the inductive step in halves.tex. Python 3.8+."""
from fractions import Fraction
from math import comb, factorial, prod


def require(condition):
    if not condition:
        raise ArithmeticError("failed rational comparison")


def bounds(b):
    n = 2 * b
    u = b - 1

    def triples(j):
        return Fraction(prod(n - 3 * i for i in range(j)), factorial(j))

    def internal(j):
        return (2 ** j) * comb(u, j)

    def external(j):
        return (2 ** j) * comb(b, j)

    def matchings(j):
        general = 2 ** (j // 2 + 1)
        return min(general, 4 + Fraction(general, b))

    def one(e):
        r = (b + 1) // 2 - 1 + e
        t = u - r
        return triples(r) * triples(t) / (comb(n - 2, r) * comb(n - 4, t))

    def two(r):
        t = u - r
        x, v = sorted((r, t))
        first = Fraction(internal(r) * internal(t), comb(n - 1, 2 * r + 1))
        second = min(1, Fraction(external(x), comb(n - 3, x)))
        third = Fraction(matchings(v), comb(n - 3, v))
        return first * second * third

    B1 = 20 * n * comb(n, 3) * max(one(0), one(1))
    B2 = 8 * comb(n, 2) ** 2 * sum(two(r) for r in range(b))
    return B1, B2


def main():
    maximum = Fraction(0)
    largest_index = None
    for b in range(63, 200):
        one, two = bounds(b)
        require(one + two < Fraction(99, 100))
        if one + two > maximum:
            largest_index = b
            maximum = one + two
    require(largest_index == 63)
    print("All 137 sums below 99/100. Largest at b =", largest_index)

    require(Fraction(256, 27) > 9)
    require(Fraction(2 ** 5, 3 ** 4) < Fraction(4, 5) ** 4)
    require(Fraction(2 ** 3, 4 ** 2) < Fraction(4, 5) ** 2)
    require(8 ** 4 * 2 < 10 ** 4)
    b = 200
    one = Fraction(20480 * b ** 4, 2 ** (b // 4 - 1))
    two = 640 * b ** 6 * Fraction(4, 5) ** (b - 1)
    require(one + two < Fraction(61, 1000))
    require(Fraction(b + 1, b) ** 16 < 2)
    require(Fraction(b + 1, b) ** 6 * Fraction(4, 5) < 1)
    print("Tail bound at b = 200 below 61/1000. Both ratio tests passed.")


if __name__ == "__main__":
    main()
