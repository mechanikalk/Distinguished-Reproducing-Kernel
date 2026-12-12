"""Matched shift batches on the same degree-d Gaussian period algebra.

This isolates Algorithm 3.3 Step 6 of Lenstra and Pomerance's author preprint
https://math.dartmouth.edu/~carlp/aks0324one.pdf#page=10 .
The single period pair (2*d+1, d) here is chosen independently of their
period-system search. This is a comparison of two shift counts and excludes
all selection, construction, validation and zero-shift work. Both procedures
use the same FLINT arithmetic in the degree-d quotient. The Lean executable
instead keeps the trivial character, with d+1 independent coordinates.

Run with python-flint 0.8.0, or use PYTHONPATH=runtime python3 -B
benchmark_period_shifts.py with the bundled Python 3.13 extension.
"""

from math import gcd, isqrt
from platform import machine, python_version
from statistics import median
from time import perf_counter_ns

import flint
from flint import arb, fmpz, fmpz_mod_poly_ctx


def floor_certified(value):
    """Require the whole Arb enclosure to give the same floor."""
    result = value.floor().unique_fmpz()
    if result is None:
        raise ArithmeticError(f"Ambiguous floor for {value}")
    return int(result)


def order_of_square(n, r):
    """Return the first j > 0 for which n^j belongs to {1, -1} mod r."""
    if gcd(n, r) != 1:
        raise ValueError("The multiplier must be a unit")
    square = pow(n, 2, r)
    current = 1
    for j in range(1, (r - 1) // 2 + 1):
        current = current * square % r
        if current == 1:
            return j
    raise ArithmeticError("No return on the reciprocal quotient")


def parameters(n):
    log_n = arb(n).log()
    bits_real = log_n / arb(2).log()
    target = max(floor_certified(bits_real**2 / 3),
                 floor_certified(log_n ** (arb(46) / 25))) + 1
    for d in range(target, 2 * target):
        r = 2 * d + 1
        if fmpz(r).is_prime() and n % r and order_of_square(n, r) == d:
            break
    else:
        raise ArithmeticError("No suitable period pair in the degree interval")
    b = floor_certified((arb(d) / 3).sqrt() * bits_real)
    k = n.bit_length() * isqrt(2 * d) // 4 + 2
    if not (n.bit_length() >= 32 and (n.bit_length() - 1)**2 < 3*d
            and 0 < k - 1 < b and n > max(b, d, r)):
        raise ValueError("Invalid parameters")
    print(f"n={n} bits={n.bit_length()} D={target} d={d} r={r} "
          f"ord_r(n^2)={d} b={b} k={k} reduced_positive={k-1}")
    return d, r, b, k


def build_quotient(n, d, r):
    """S_j(z + z^-1) = z^j + z^-j. Quotient by 1+S_1+...+S_d."""
    ring = fmpz_mod_poly_ctx(n)
    x = ring.gen()
    prev, current = ring(2), x
    modulus = ring(1)
    index = n % r
    # Use S_(r-i) = S_i on the nontrivial r-th roots.
    index = min(index, r - index)
    if not 1 <= index <= d:
        raise ValueError("Invalid reciprocal index")
    target = None
    for i in range(1, d + 1):
        modulus += current
        if i == index:
            target = current
        prev, current = current, x * current - prev
    if modulus.degree() != d or target is None:
        raise ArithmeticError("Period polynomial construction failed")
    return x, modulus, target % modulus


def benchmark_prime(n):
    if not fmpz(n).is_prime():
        raise ValueError(f"Expected a prime, got {n}")
    d, r, b, k = parameters(n)
    x, modulus, target = build_quotient(n, d, r)
    x_to_n = x.pow_mod(n, modulus)
    if x_to_n != target or not modulus.is_irreducible():
        raise ArithmeticError("Zero-shift identity or irreducibility failed")

    def passes(a):
        return (x + a).pow_mod(n, modulus) == x_to_n + a

    if not passes(1):
        raise ArithmeticError("Warm-up congruence failed")
    print("  degree_verified=true irreducible=true zero_shift=true")
    labels = ("LP", "reduced")
    durations = {key: [] for key in labels}
    for run in range(3):
        for label in (labels if run % 2 == 0 else labels[::-1]):
            expected = b if label == "LP" else k - 1
            start = perf_counter_ns()
            passed = sum(passes(a) for a in range(1, expected + 1))
            elapsed = perf_counter_ns() - start
            if passed != expected:
                raise ArithmeticError(f"Only {passed} of {expected} passed")
            durations[label].append(elapsed / 1_000_000)
    for label, times in durations.items():
        print(f"  {label} all_passed=true times_ms={[round(t, 3) for t in times]} "
              f"median_ms={median(times):.3f}")
    print(f"  median_ratio={median(durations['LP']) / median(durations['reduced']):.3f}x")


def check_composite(p, q):
    if not (p < q and fmpz(p).is_prime() and fmpz(q).is_prime()):
        raise ValueError("Expected two distinct prime factors")
    n = p * q
    d, r, b, _ = parameters(n)
    if p <= max(b, d, r):
        raise ArithmeticError("Trial division would already find this factor")
    x, modulus, target = build_quotient(n, d, r)
    x_to_n = x.pow_mod(n, modulus)
    shifted = (x + 1).pow_mod(n, modulus)
    if x_to_n == target or shifted == x_to_n + 1 or shifted == target + 1:
        raise ArithmeticError("Expected the composite to fail all three checks")
    print(f"  factors={p}*{q} trial_passed=true zero_shift=false "
          "first_positive_vs_x_to_n=false first_positive_vs_period=false")


if __name__ == "__main__":
    flint.ctx.threads = 1
    flint.ctx.prec = 128
    print(f"Python {python_version()} {machine()} python-flint {flint.__version__} "
          f"FLINT {flint.__FLINT_VERSION__} threads={flint.ctx.threads}")
    for candidate in (2_147_483_659, 549_755_813_911):
        benchmark_prime(candidate)
    check_composite(100_003, 100_019)
