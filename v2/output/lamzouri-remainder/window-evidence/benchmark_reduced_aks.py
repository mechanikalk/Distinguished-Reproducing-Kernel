"""Matched AKS Step 5 benchmark using python-flint.

Run from this directory with PYTHONPATH=runtime python3 -B benchmark_reduced_aks.py
using Python 3.13 for the bundled FLINT extension.

All prime cases force the full polynomial batch, even when trial division alone
could decide primality. Timings exclude modulus selection, order computation,
totient computation, and shared polynomial setup. Reduced timings include testing
every potential divisor from 2 through s². The composite is an untimed check.
"""

from itertools import count
from math import gcd, isqrt
from platform import machine, python_version
from statistics import median
from time import perf_counter_ns

import flint
from flint import arb, fmpz, fmpz_mod_poly_ctx


def floor_certified(x):
    """Require the entire Arb interval to give the same floor."""
    result = x.floor().unique_fmpz()
    if result is None:
        raise ArithmeticError(f"Ambiguous floor for {x}")
    return int(result)


def first_modulus(n, threshold):
    """Find the first coprime r with ord_r(n) strictly above threshold."""
    # ord_r(n) <= phi(r) <= r - 1 excludes every smaller candidate.
    for r in count(threshold + 2):
        if gcd(n, r) != 1:
            continue
        base = n % r
        value = base
        order = 1
        while value != 1:
            value = value * base % r
            order += 1
        if order > threshold:
            return r, order


def parameters(n):
    bits = n.bit_length()
    log_n = arb(n).log() / arb(2).log()
    original_d = floor_certified(log_n**2)
    reduced_d = (bits - 1) ** 2
    original = first_modulus(n, original_d)
    reduced = first_modulus(n, reduced_d)
    if original != reduced:
        raise ValueError(f"Unmatched auxiliary moduli for {n}")
    r, order = original
    phi = sum(gcd(i, r) == 1 for i in range(1, r))
    full = floor_certified(log_n * arb(phi).sqrt())
    s = (bits * isqrt(phi) + 2) // 4 + 1
    if not (n > max(r, s * s) and 0 < s < full):
        raise ValueError(f"Invalid test range for {n}")
    print(f"n={n} bits={bits} D_original={original_d} D_reduced={reduced_d} "
          f"r={r} order={order} phi={phi} original_shifts={full} "
          f"reduced_shifts={s} trial_limit={s * s}")
    return r, full, s


def trial_check(n, limit):
    for divisor in range(2, limit + 1):
        if n % divisor == 0:
            raise ValueError(f"{n} has a small factor {divisor}")


def congruence_test(n, r):
    x = fmpz_mod_poly_ctx(n).gen()
    modulus = x**r - 1
    x_to_n = x ** (n % r)

    def passes(a):
        return (x + a).pow_mod(n, modulus) == x_to_n + a

    return passes


def benchmark_prime(n):
    if not fmpz(n).is_prime():
        raise ValueError(f"Expected a prime input, got {n}")
    r, full, s = parameters(n)
    passes = congruence_test(n, r)
    if not passes(1):
        raise ArithmeticError("Warm-up congruence failed")
    durations = {"original": [], "reduced": []}
    labels = ("original", "reduced")
    for run in range(3):
        for label in (labels if run % 2 == 0 else labels[::-1]):
            expected = full if label == "original" else s
            start = perf_counter_ns()
            if label == "reduced":
                trial_check(n, s * s)
            passed = sum(passes(a) for a in range(1, expected + 1))
            elapsed = perf_counter_ns() - start
            if passed != expected:
                raise ArithmeticError(f"{label} passed {passed} of {expected} shifts")
            durations[label].append(elapsed / 1_000_000)
    for label, times in durations.items():
        print(f"  {label} all_passed=true times_ms={[round(t, 3) for t in times]} "
              f"median_ms={median(times):.3f}")
    print(f"  median_ratio={median(durations['original']) / median(durations['reduced']):.3f}x")


def check_composite(p, q):
    if not (p < q and fmpz(p).is_prime() and fmpz(q).is_prime()):
        raise ValueError("Expected two distinct prime factors")
    n = p * q
    r, _, s = parameters(n)
    trial_check(n, s * s)
    passes = congruence_test(n, r)
    mismatch = next((a for a in range(1, s + 1) if not passes(a)), None)
    if mismatch is None:
        raise ArithmeticError("Composite passed all reduced shifts")
    print(f"  factors={p}*{q} trial_passed=true first_common_mismatch={mismatch}")


if __name__ == "__main__":
    flint.ctx.threads = 1
    flint.ctx.prec = 128
    print(f"Python {python_version()} {machine()} python-flint {flint.__version__} "
          f"FLINT {flint.__FLINT_VERSION__} threads={flint.ctx.threads}")
    for candidate in (100_043, 6_000_073, 17_179_869_209):
        benchmark_prime(candidate)
    check_composite(100_003, 100_019)
