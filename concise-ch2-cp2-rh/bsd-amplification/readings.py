"""Finite checks on actual signed totals and the two signs of a fixed point."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path

observations = run_path(str(Path(__file__).resolve().parents[1] / "bsd-ordinates/readings.py"))
rows = observations["rows"]
curve = observations["curve"]
spacing = observations["spacing"]


def jump(T, i):
    return T[i] - 2*T[i - 1] + T[i - 2]


def readings(A, B):
    mask = curve["omitted"](A, B)
    assert mask and mask % 2 == 0
    cases = pairs = 0
    layers = rows["layers"](A, B)
    for i, H in enumerate(layers):
        T = rows["totals"](H)
        R = jump(T, 4)
        assert jump(T, 2) == i and R == i*(i+1)//2
        for p in rows["PRIMES"]:
            if mask % p == 0 or p*p > rows["LIMIT"]:
                continue
            x = jump(T, p)
            assert x - jump(T, 2) == layers[0][p]
            g = (x - jump(T, 2))*x - jump(T, p*p)
            assert g + R == p
            cases += 1
            for c in range(1, p):
                P = sum(H[1:c+1])
                for a in (0, p-1, p//2):
                    n = p*c+a
                    v = spacing(H, n, p)
                    assert p*v - g*v == R*v
                    assert v + (p-1-a)*P == p*T[c]
                    for q in (1, 7, p+1):
                        b = q//2
                        m = q*c+b
                        u = spacing(H, m, q)
                        assert q*v - p*u == (q*(a+1)-p*(b+1))*P
                        for k in (1, 2, 5, 11):
                            if 2*k*abs(P) <= c*c:
                                assert k*abs(q*v - p*u) <= n*m
                        pairs += 1
    return cases, pairs


def progression():
    x, y = Fraction(1, 4), Fraction(9, 8)
    assert curve["error"](5, 0, x, y) == 0
    primes = (17, 19)
    signs = (y, -y)
    period = 17*19
    for q in primes:
        assert curve["omitted"](5, 0) % q
    a = next(c for c in range(period) if all(
        (c - Y).numerator % q == 0 for q, Y in zip(primes, signs)))
    first = a + period*((19**2 - a + period - 1)//period)
    for c in range(first, first + 20*period, period):
        for q, Y in zip(primes, signs):
            assert q*q <= c
            gap = Y.denominator*c - Y.numerator
            # Every prime divisor is either q or divides the smaller quotient.
            assert gap % q == 0 and 0 < gap//q < c
            assert curve["error"](5, 0, observations["residue"](x, q), c) % q == 0
    print("Residue", a, "period", period, "first cutoff used", first)
    print("First gaps", 8*first - 9, 8*first + 9, "quotients",
          (8*first - 9)//17, (8*first + 9)//19)


if __name__ == "__main__":
    progression()
    samples = [readings(A, B) for A, B in ((5, 0), (-1, 1), (-1, 0), (0, 8))]
    print("Jump checks", sum(s[0] for s in samples), "spacing pairs", sum(s[1] for s in samples))
