"""Finite checks of the same signed observations. They imply no tail bound."""
from fractions import Fraction
from itertools import accumulate
from math import isqrt, lcm
from pathlib import Path
from runpy import run_path

grid = run_path(str(Path(__file__).resolve().parents[1] / "bsd-square-grids/readings.py"))
rows = grid["rows"]
curve = rows["general"]
spacing = grid["spacing"]


def supply(A, B, c, lower):
    """Choose l divisible by the mask and all possible small prime divisors."""
    mask = curve["omitted"](A, B)
    l = lcm(mask, *range(1, max(c, lower, 1 - A) + 1))
    g = B - c*c
    x = l*g
    v = x*x + A if x else 1
    assert v > 0
    R = l*v + 1
    assert curve["error"](A, B, x, c) == g*R
    p = next((d for d in range(2, isqrt(R)+1) if R % d == 0), R)
    assert mask % p and p > max(c, lower)
    assert curve["error"](A, B, x % p, c) % p == 0
    return p, x % p


def residue(q, p):
    return q.numerator * pow(q.denominator, -1, p) % p


def observe(A, B, p, marks, y):
    """Read all remaining hits after fixing the entire preceding list."""
    hits = {1 + a + p*c for a in range(p) for c in range(p)
            if curve["error"](A, B, a, c) % p == 0}
    old = {1 + a + p*c for a, c in marks}
    assert len(old) == len(marks) and old <= hits
    left = hits - old
    i = len(marks)
    layers = rows["layers"](A, B)
    G, H = layers[i:i+2]
    U, V = (rows["totals"](row) for row in (G, H))
    jump = lambda T: T[p] - 2*T[p-1] + T[p-2]
    assert jump(U) == G[p] == p - len(left)
    signs = []
    for t in sorted(left):
        rest = left - {t}
        assert sum(left) - sum(rest) == t
        assert jump(V) == H[p] == p - len(rest) == G[p]+1
        n = t-1
        c, a = divmod(n, p)
        assert c < p
        for J in layers[:4]:
            v = spacing(J, n, p)
            P = sum(J[1:c+1])
            T = sum(accumulate(J[:c+1]))
            assert v + (p-a-1)*P == p*T
            if not c:
                assert v == 0
                continue
            assert (p*c)**2 <= n*n <= 4*(p*c)**2
            for k in (1, 2, 5, 11):
                if 2*k*abs(T) <= c*c and 2*k*abs(P) <= c*c:
                    assert k*p*abs(v) <= n*n
                if 8*k*p*abs(v) <= n*n and 2*k*abs(P) <= c*c:
                    assert k*abs(T) <= c*c
        if a == residue(Fraction(1, 4), p) and c in {residue(y, p), residue(-y, p)}:
            signs.append((c, t, sum(rest), spacing(H, n, p)))
    if p > 2*abs(y.numerator):
        assert len(signs) == 2 and sum(s[0] for s in signs) == p
        assert all(2*y.denominator*s[0] >= p for s in signs)
    if (A, B, p, i) == (5, 0, 11, 0):
        assert len(signs) == 2 and sum(s[0] for s in signs) == p
        assert signs == [(3, 37, 649, 45), (8, 92, 594, 340)]
        for _, t, _, v in signs:
            assert 3*abs(v) <= (t-1)**2 < 3*p*abs(v)
        print("p=11, initial count and sum", len(left), sum(left))
        print("ordinate, loss, remaining index sum, signed spacing", signs)
    if (A, B, p, i) == (5, 0, 17, 0):
        # A finite test at one tolerance may distinguish two columns.
        assert {20, 31} <= left
        assert divmod(19, p) == (1, 2) and divmod(30, p) == (1, 13)
        assert 4*p*abs(spacing(H, 19, p)) == 204 <= 19**2
        assert 4*p*abs(spacing(H, 30, p)) == 952 > 30**2
    return len(left)


def main():
    samples = 0
    cells = 0
    for A, B in ((-1, 1), (-1, 0)):
        for c in range(5):
            for lower in (1, 4, 6):
                supply(A, B, c, lower)
                samples += 1
    for A, B, y in ((-1, 1, Fraction(7, 8)), (5, 0, Fraction(9, 8))):
        assert curve["error"](A, B, Fraction(1, 4), y) == 0
        for p in rows["PRIMES"]:
            if p*p > rows["LIMIT"] or curve["omitted"](A, B) % p == 0:
                continue
            for marks in ((), ((0, B),)):
                cells += observe(A, B, p, marks, y)
    print("Prime constructions", samples, "remaining cells", cells, "layers per cell", 4)


if __name__ == "__main__":
    main()
