"""Finite checks of the two losses on y² = x³ + 8. No input to Lean."""
from fractions import Fraction
from itertools import accumulate
from pathlib import Path
from runpy import run_path


base = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
A, B = 0, 8
POINTS = {"free": (Fraction(-7, 4), Fraction(13, 8)),
          "root": (-2, 0), "miss": (0, 0)}


def residue(z, p):
    return z.numerator * pow(z.denominator, -1, p) % p


def scan(p, marked=None):
    """Count remaining hits, sum their positions and sum all prefix counts."""
    count = positions = area = 0
    for t in range(1, p*p + 1):
        y, x = divmod(t - 1, p)
        if (x, y) != marked and base["error"](A, B, x, y) % p == 0:
            count += 1
            positions += t
        area += count
    return count, positions, area


def check():
    layers = base["layers"](A, B)
    F, G = next(layers), next(layers)
    total = tuple(accumulate(accumulate(G)))
    examples = {(7, 13), (23, 25)}
    trials = splits = 0
    print("p n N T(n) U_empty U_mark delta N² mark t d |t delta| |d delta| pass_t pass_d")
    for p in base["PRIMES"]:
        if p > 37 or base["omitted"](A, B) % p == 0:
            continue
        c, r, area = scan(p)
        assert p - c == F[p]
        marked = {}
        for name, point in POINTS.items():
            x, y = (residue(z, p) for z in point)
            b, s, remaining = scan(p, (x, y))
            t, d = r - s, area - remaining
            if name == "miss":
                assert (c - b, t, d) == (0, 0, 0)
            else:
                assert (c - b, t, d) == (1, 1 + x + p*y, p*p - x - p*y)
            marked[name] = b, t, d

        # Independently omit multiples before taking the divisor pass.
        masked = [0]*len(F)
        for j in range(1, len(F)):
            if j % p:
                for k in range(j, len(F), j):
                    masked[k] += F[j]
        masked_total = tuple(accumulate(accumulate(masked)))
        for n in range(1, len(G) // p):
            N = p*(n + 1) - 1

            def stride(q):
                return sum((N + 1 - q*j)*G[j] for j in range(1, N//q + 1))

            first, second = stride(p), stride(p*p)

            def read(count):
                # BMvRead at depth one, using the count from each actual scan.
                return total[N] - (p - count - 1)*first + p*second

            original = read(c)
            tests = {}
            for name, (count, t, d) in marked.items():
                value = read(count)
                delta = original - value
                trials += 1
                if name == "miss":
                    assert delta == 0
                    continue
                assert value == masked_total[N]
                assert delta == p*total[n]
                a, b = abs(t*delta), abs(d*delta)
                tests[name] = a <= N*N, b <= N*N
                if (p, n) in examples:
                    print(p, n, N, total[n], original, value, delta, N*N, name,
                          t, d, a, b, *tests[name])
            opposite = tests["free"] == (False, True) and tests["root"] == (True, False)
            splits += opposite
            if (p, n) in examples:
                assert opposite
                examples.remove((p, n))
    assert not examples
    print(trials, "insertions checked including", trials//3, "misses.")
    print(splits, "endpoints where only d passes for the free point and only t for the root.")


if __name__ == "__main__":
    check()
