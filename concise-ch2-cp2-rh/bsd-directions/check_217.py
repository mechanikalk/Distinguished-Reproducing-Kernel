"""Ordinary-coordinate checks for the rank and central order at d = 217 and d = 37.

Uses only integers and rational intervals. This is separate from the Lean
checker. See ORDER.md and THIRTY-SEVEN.md for the implications and the external inputs.
"""
from fractions import Fraction as F
from math import isqrt

D = 217
LIMIT = 6000
SCALE = 10**12
TOP = F(217, 218)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def quartic(d, b, p, modulus):
    """Can a primitive pair pass the second cubic test at this prime power?"""
    squares = {y*y % modulus for y in range(modulus)}
    factor = -3*d*d
    check(factor % b == 0, "Not a divisor")
    return any((b*m**4 + 6*d*m*m*z*z + (factor//b)*z**4) % modulus in squares
               for m in range(modulus) for z in range(modulus)
               if m % p or z % p)


def descent():
    # The original image has positive representatives among the eight
    # products of the distinct primes in 3d. Check the generating readings.
    check(D == 7 * 31, "Parameter")
    for x, y, b, a in ((-42, 3185, 7, 5), (1302, 47089, 31, 7)):
        check(y*y == x**3 + D**3 and x+D == b*a*a, "Original class")
    classes = {1}
    for prime in (3, 7, 31):
        classes |= {prime*x for x in classes}
    check(len(classes) == 8, "Original image")
    failed = {}
    for b in sorted(classes | {-a for a in classes}):
        for p, m in ((2, 16), (3, 9), (7, 49)):
            if not quartic(D, b, p, m):
                failed[b] = m
                break
    check(set(failed) == (classes | {-a for a in classes}) - {1, -3},
          "Companion image")
    return failed


def prime_count(p, d):
    squares = [0] * p
    for y in range(p):
        squares[y*y % p] += 1
    cube = d**3
    return sum(squares[(x**3 + cube) % p] for x in range(p))


def coefficients(limit=LIMIT, d=D):
    # Sieve the smallest prime factors, count the affine points once
    # at each good prime, then use the one-prime repetition rule.
    least = list(range(limit + 1))
    for p in range(2, isqrt(limit)+1):
        if least[p] == p:
            for n in range(p*p, limit+1, p):
                if least[n] == n:
                    least[n] = p
    a = [0, 1] + [0] * (limit-1)
    for n in range(2, limit+1):
        p = least[n]
        if 6*d % p == 0:
            continue
        if p == n:
            a[p] = p - prime_count(p, d)
        elif (n//p) % p == 0:
            a[n] = a[p]*a[n//p] - p*a[n//p//p]
        else:
            a[n] = a[p]*a[n//p]
        check(abs(a[n]) <= n, "Coefficient bound")
    return a


def upper(poly, x):
    """Round the Horner recursion upwards at each step, in units 1/SCALE."""
    p, q = x.numerator, x.denominator
    check(0 <= p <= q, "Endpoint")
    acc = 0
    for a in reversed(poly):
        acc = a*SCALE - ((-p*acc)//q)
    return F(acc, SCALE)


def sign_test(a, top=TOP, low=F(4, 5), high=F(91, 100)):
    limit = len(a)-1
    check(limit > 1 and a[1] == 1 and 0 < low < high < top < 1, "Series")
    # For n > limit the same majorant n² top^(n-2) works for both
    # g and g'. Bound all ratios by the first one.
    n = limit+1
    ratio = F((n+1)**2, n*n)*top
    tail = F(1, 50)
    check(ratio < 1 and n*n*top**(n-2) < tail*(1-ratio), "Tail")
    negatives = [max(-c, 0) for c in a[1:]]
    check(upper(negatives, low) + tail < F(1, 5), "Small argument")
    check(upper(a[1:], high) + tail < -F(1, 10), "Large argument")
    derivative = [(n-1)*a[n] for n in range(2, limit+1)]
    pos = [max(c, 0) for c in derivative]
    neg = [min(c, 0) for c in derivative]
    # The positive polynomial is increasing and the negative one
    # decreasing. A failed enclosure is subdivided, never accepted.
    todo = [(low, top)]
    intervals = []
    while todo:
        left, right = todo.pop()
        bound = upper(pos, right) + upper(neg, left) + tail
        if bound < 0:
            intervals.append((left, right, bound))
            continue
        check(right-left > F(1, 10**6), "Unresolved derivative interval")
        mid = (left+right)/2
        todo.extend(((mid, right), (left, mid)))
    check(intervals[0][0] == low and intervals[-1][1] == top and
          all(x[1] == y[0] for x, y in zip(intervals, intervals[1:])), "Coverage")
    return intervals


def split_example():
    """The two cubics at d=37 each supply one nontrivial class."""
    d = 4**3 - 3**3
    check(d == 37 and all(d % j for j in range(2, isqrt(d)+1)), "Prime")
    x = F(-3*d, 4)
    y = F(d*d, 8)
    check(y*y == x**3 + d**3 and x+d == F(d, 4), "Original at 37")
    check((3*y)**2 == x*(x*x + 6*d*x - 3*d*d), "Companion at 37")
    check(not quartic(d, -1, 3, 9), "Companion obstruction at 37")
    a = coefficients(1000, d)
    return a, sign_test(a, F(d, d+1), F(1, 2), F(4, 5))


if __name__ == "__main__":
    print("d =", D)
    failures = descent()
    for modulus in (16, 9, 49):
        print("Excluded modulo", modulus, sorted(b for b, m in failures.items() if m == modulus))
    values = coefficients()
    print("Nonzero coefficients through", LIMIT, sum(v != 0 for v in values))
    parts = sign_test(values)
    print("Derivative intervals", len(parts))
    print("Largest upper bound including tail", max(v for _, _, v in parts))
    values, parts = split_example()
    print("d = 37")
    print("Nonzero coefficients through", len(values)-1, sum(v != 0 for v in values))
    print("Derivative intervals", len(parts))
    print("Largest upper bound including tail", max(v for _, _, v in parts))
