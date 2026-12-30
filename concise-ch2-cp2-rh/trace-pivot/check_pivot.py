"""Check the row elimination and both inverse laws on small exact matrices."""
from fractions import Fraction as F
from itertools import product


def trace(a):
    return sum((row[i] for i, row in enumerate(a)), F(0))


def entry(a, b, i, j):
    return sum((x * b[k][j] for k, x in enumerate(a[i])), F(0))


def scaled(a, d):
    return all(entry(a, a, i, j) == d * x
               for i, row in enumerate(a) for j, x in enumerate(row))


def count(a, d):
    assert d and scaled(a, d)
    if not a:
        return 0
    j = next((k for k, x in enumerate(a[-1]) if x), None)
    if j is None:
        return count([row[:-1] for row in a[:-1]], d)
    h = a[-1][j]
    b = [[h * x - row[j] * a[-1][k] for k, x in enumerate(row)] for row in a]
    assert scaled(b, h * d)
    assert trace(b) == h * (trace(a) - d)
    assert not any(b[-1])
    return 1 + count([row[:-1] for row in b[:-1]], h * d)


def examples():
    for n, r, scales in [(2, 2, (-2, -1, 1, 2)), (3, 1, (1,))]:
        for flat in product(map(F, range(-r, r + 1)), repeat=n * n):
            a = [flat[i:i+n] for i in range(0, n*n, n)]
            for d in map(F, scales):
                if scaled(a, d):
                    yield a, d


def shift(a, t):
    return [[x + t * (i == j) for j, x in enumerate(row)] for i, row in enumerate(a)]


def check_inverse(p, d):
    s = shift([[2 * x for x in row] for row in p], -d)
    t = trace(s) / (len(p) + 1)
    a = shift(s, -t)
    kappa = d * d
    assert trace(a) == t
    delta = kappa - t * t
    assert delta
    b = [[x / delta for x in row] for row in shift(a, 2 * t)]
    for i, j in product(range(len(p)), repeat=2):
        assert entry(s, s, i, j) == kappa * (i == j)
        assert entry(a, b, i, j) == entry(b, a, i, j) == int(i == j)


def main():
    total = asymmetric = off_diagonal = 0
    for p, d in examples():
        m = count(p, d)
        assert 0 <= m <= len(p) and trace(p) == m * d
        check_inverse(p, d)
        total += 1
        asymmetric += any(x != p[j][i] for i, row in enumerate(p) for j, x in enumerate(row))
        off_diagonal += int(not p[-1][-1] and any(p[-1]))
    assert total == 264 and asymmetric and off_diagonal
    print(f"{total} exact trace and inverse checks passed, including {asymmetric} "
          f"asymmetric matrices and {off_diagonal} requiring an off-diagonal pivot.")


if __name__ == "__main__":
    main()
