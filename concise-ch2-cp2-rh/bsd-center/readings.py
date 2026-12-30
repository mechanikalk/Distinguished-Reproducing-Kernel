"""Exact finite checks of the central identities. No cutoff tests convergence."""

from fractions import Fraction
from itertools import accumulate
from math import lcm
from pathlib import Path
from runpy import run_path


prior = run_path(str(Path(__file__).resolve().parents[1] / "bsd-omission" / "readings.py"))
curve, total, divisors, stride = (prior[key] for key in ("curve", "total", "divisors", "stride"))
LIMIT = 96


def triangle(n):
    return n*(n+1)//2


def product(d):
    return d*(d+1)*(d+2)


def kernels():
    # Keep the two spacings past the last hit and the extra endpoint in V.
    ones = [0] + [1]*(LIMIT+1)
    T = {d: total(stride(ones, d)) for d in range(1, LIMIT+5)}
    L = {d: list(accumulate(row)) for d, row in T.items()}
    C = L[1]
    J = {}
    errors = []
    for d in range(1, LIMIT+3):
        b, c = d+1, d+2
        J[d] = [L[d][n] - 2*L[b][n] + L[c][n] for n in range(LIMIT+1)]
        V = [T[d][n] - T[c][n+1] for n in range(LIMIT+1)]
        for n, j in enumerate(J[d]):
            assert T[1][n] == triangle(n) and 6*C[n] == product(n)
            assert L[d][n] == sum(triangle(n+1-k) for k in range(d, n+1, d))
            assert abs(d*c*V[n] - 2*triangle(n)) <= 2*c*n
            if n >= d:
                i = n-d
                assert V[n]-V[i] == (i+1)//c + (n+2)//c
            if n < b:
                assert j == int(n == d)
            else:
                assert j - J[d][n-b] == V[n]
                assert abs(product(d)*V[n] - 2*(C[n]-C[n-b])) <= 4*c*b*n
            error = product(d)*j - 2*C[n]
            assert abs(error) <= 4*c*n*n
            errors.append(error)
    assert min(errors) < 0 < max(errors)
    return L, J, len(errors), max(map(abs, errors))


def check_row(row, L, J, scale):
    """Compare the integer scans against independently summed rational weights."""
    M = total(row)
    following = total(divisors(row))
    third = list(accumulate(following))
    cleared = total([0] + [(scale//d)*row[d] for d in range(1, LIMIT+1)])
    prefix = mean = mass = previous = cost = Fraction(0)
    max_mean = scaled_mass = 0
    for n in range(1, LIMIT+1):
        prefix += Fraction(row[n], n)
        mean += prefix
        mass += Fraction(M[n], product(n))
        scaled_mass += (scale//product(n))*M[n]
        assert scale*mean == cleared[n] and scale*mass == scaled_mass

        # Two summations by parts. Both terminal differences matter at d = n.
        assert third[n] == sum(row[d]*L[d][n] for d in range(1, n+1))
        assert third[n] == sum(M[d]*J[d][n] for d in range(1, n+1))
        cost += Fraction(abs(M[n]), n*(n+1))
        assert abs(third[n]-2*L[1][n]*mass) <= 4*n*n*cost

        assert (n+2)*cleared[n] == 2*(n+2)*(n+1)*scaled_mass + scale*M[n]
        assert M[n] == n*mean - 2*previous
        max_mean = max(max_mean, abs(mean))
        assert abs(M[n]) <= (3*n-2)*max_mean
        previous += mean
    return M[-1], following[-1], prefix, mean, mass


def check():
    L, J, pairs, worst = kernels()
    scale = lcm(*range(1, LIMIT+3))**3
    assert all(scale % product(d) == 0 for d in range(1, LIMIT+1))
    samples = 0
    for model in prior["MODELS"]:
        row = curve["coefficients"](*model)[:LIMIT+1]
        for _ in range(5):
            check_row(row, L, J, scale)
            samples += 1
            row = divisors(row)

    # The unit impulse has M(n) = n but its next layer has triangular totals.
    # Control of the first layer alone cannot justify dropping the signed mass.
    n = LIMIT
    impulse = [0, 1] + [0]*(n-1)
    assert check_row(impulse, L, J, scale) == (
        n, triangle(n), 1, n, Fraction(n, 2*(n+2)))

    # Reciprocal prefixes alternate forever. Their running sum is 0 or 1,
    # so even a vanishing average need not force small individual prefixes.
    alternating = [0, 1] + [2*d*(-1)**(d+1) for d in range(2, n+1)]
    value, _, prefix, mean, _ = check_row(alternating, L, J, scale)
    assert (value, prefix, mean) == (-n, -1, 0)

    # Prescribe totals with mass (-1)^(d+1)/(d+2) from d = 2 onward.
    # Removing the endpoint term in the mean formula would lose quadratic growth.
    target = [0, 1, -10] + [(-1)**(d+1)*d*(2*d+3) for d in range(3, n+1)]
    signed = [0, 1] + [target[d]-2*target[d-1]+target[d-2] for d in range(2, n+1)]
    assert total(signed) == target
    value, _, _, mean, mass = check_row(signed, L, J, scale)
    assert (value, mean, mass) == (-n*(2*n+3), -(2*n+1), Fraction(-1, n+2))
    return {"limit": n, "curve_rows": samples, "controls": 3,
            "endpoints": (samples+3)*n, "kernel_pairs": pairs,
            "max_kernel_error": worst, "signed_total": value}


def prime_checks():
    """Check both branches, retaining the same masks and divisor passes."""
    examples = {}
    checked = 0
    for model in prior["MODELS"]:
        mask = curve["omitted"](*model)
        row = curve["coefficients"](*model)
        for i in range(1, 5):
            row = divisors(row)
            for p in curve["PRIMES"]:
                if p*p >= len(row):
                    break
                if mask % p == 0 or p <= i*i or abs(row[p]) >= p:
                    continue
                c = curve["count"](*model, p) - 1 - i
                assert c + row[p] == p
                m = lcm(*range(1, p))
                for scale in (m, (p+1)*m):
                    assert scale % p
                    l = p*scale
                    a = total([0] + [row[d]*(l//d) for d in range(1, p+1)])[p]
                    assert (a + scale*c) % p == 0
                    assert (a % p == 0) == (c == p)
                    b = p*p if a % p == 0 else p
                    assert row[b] != 0
                    if b != p:
                        assert row[b] < 0
                    if model == (-1, 0) and i == 2 and scale == m and p in (5, 7):
                        examples[p] = (c, l, a, b, row[b])
                    checked += 1
    return checked, examples


if __name__ == "__main__":
    print(check())
    print(prime_checks())
