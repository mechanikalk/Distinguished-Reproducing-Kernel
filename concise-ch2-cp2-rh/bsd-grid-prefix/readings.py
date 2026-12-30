"""Unmodified scans in ordinary coordinates. No numerical input to Lean."""
from functools import lru_cache
from itertools import accumulate
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
A, B = 0, 8
P = 37
OTHER = (0, 14)


def hits(a, b, p):
    """Return the indices in the original order, starting at 1."""
    return [1 + x + p*y for y in range(p) for x in range(p)
            if (x**3 + a*x + b - y*y) % p == 0]


def prefix(indices, n):
    upto = [t for t in indices if t <= n]
    return len(upto), sum(upto)


def high(p):
    """Use (1,3) and the other tangent intersection (-7/4,13/8), with both signs available."""
    for x, y in [(1, 3), (-7*pow(4, -1, p) % p, 13*pow(8, -1, p) % p)]:
        yield 1 + x + p*max(y % p, -y % p)


def samples(indices, ts):
    return [prefix(indices, n)[1] for t in ts for n in (t-1, t)]


@lru_cache(None)
def readings(p=P):
    """Check every pair in signed range, including singular alternatives."""
    original = hits(A, B, p)
    terminal = prefix(original, p*p)
    ts = tuple(high(p))
    expected = samples(original, ts)
    equal, close = [], []
    errors = []
    for a in range(-(p//2), p//2+1):
        for b in range(-(p//2), p//2+1):
            trial = hits(a, b, p)
            if prefix(trial, p*p) == terminal:
                equal.append((a, b))
            actual = samples(trial, ts)
            error = max(abs(x-y) for x, y in zip(actual, expected))
            if 4*error <= p*p:
                close.append((a, b))
            if (a, b) != (A, B):
                errors.append((error, a, b))
    return terminal, ts, expected, equal, close, min(errors)


def changes(p=P):
    if not base["omitted"](A, B) % p:
        raise ValueError("Omitted prime")
    for i, layer in enumerate(base["layers"](A, B)):
        double = list(accumulate(accumulate(layer)))
        change = double[p] - double[p-1]
        jump = change - double[p-1] + double[p-2]
        yield i, double[p], change, jump, layer[p]


def report():
    terminal, ts, values, equal, close, best = readings()
    print("Equation", (A, B), "prime", P, "square", P*P, "tolerance", P*P//4)
    print("Terminal count and position sum", terminal)
    print("Same terminal pair", equal)
    print("Two high indices", ts)
    print("Original four position sums", values)
    print("Other four position sums", samples(hits(*OTHER, P), ts))
    print("Within tolerance among all", P*P, "pairs", close)
    print("Smallest maximum error for a different pair and its coefficients", best)
    print("Depth, total, first difference, second difference, prime entry")
    for row in changes():
        print(*row)


if __name__ == "__main__":
    report()
