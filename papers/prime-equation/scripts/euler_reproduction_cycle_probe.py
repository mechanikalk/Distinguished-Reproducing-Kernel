#!/usr/bin/env python3
"""Cycle probes for the Euler-factor reproduction hypothesis.

This tests possibility 5 from the CH2 denominator-cycle discussion:

    finite cycles might arise at the Euler-factor reproduction layer.

The script deliberately separates three meanings:

1. Local exponent reproduction for one rational Euler shadow.
2. The ordered sequence of rational-prime Euler shadow types.
3. Coefficient states of the Dedekind-zeta series zeta_{Q(i)}.

The expected result is subtle:

- local Euler factors do have finite state cycles after natural finite
  quotients, e.g. inert factors have parity period 2;
- the ordered sequence of prime shadow types is not periodic in samples;
- exact coefficient sequences are not finite cycles without quotienting.
"""

from __future__ import annotations

import argparse
import math
from collections.abc import Sequence


def rational_sieve(limit: int) -> bytearray:
    if limit < 2:
        return bytearray(limit + 1)
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    sieve[4::2] = b"\x00" * (((limit - 4) // 2) + 1)
    stop = math.isqrt(limit)
    for p in range(3, stop + 1, 2):
        if sieve[p]:
            start = p * p
            step = 2 * p
            sieve[start::step] = b"\x00" * (((limit - start) // step) + 1)
    return sieve


def nth_prime_upper_bound(index: int) -> int:
    small = [2, 3, 5, 7, 11]
    if index < 1:
        raise ValueError("index must be positive")
    if index <= len(small):
        return small[index - 1]
    n = float(index)
    return int(n * (math.log(n) + math.log(math.log(n))) * 1.10) + 16


def first_primes(count: int) -> list[int]:
    limit = nth_prime_upper_bound(count)
    while True:
        sieve = rational_sieve(limit)
        primes = [n for n, is_prime in enumerate(sieve) if is_prime]
        if len(primes) >= count:
            return primes[:count]
        limit *= 2


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def chi_minus4(n: int) -> int:
    if n % 2 == 0:
        return 0
    return 1 if n % 4 == 1 else -1


def euler_shadow_type(p: int) -> str:
    if p == 2:
        return "R"  # ramified
    if p % 4 == 1:
        return "S"  # split
    if p % 4 == 3:
        return "I"  # inert
    raise ValueError(f"{p} is not a rational prime")


def local_euler_coeff(p: int, exponent: int) -> int:
    """Coefficient of p^exponent in zeta_{Q(i)} rational local shadow."""

    if exponent < 0:
        raise ValueError("exponent must be nonnegative")
    kind = euler_shadow_type(p)
    if kind == "R":
        return 1
    if kind == "S":
        return exponent + 1
    if kind == "I":
        return 1 if exponent % 2 == 0 else 0
    raise AssertionError("unreachable")


def find_sample_period(seq: Sequence[object], max_period: int, start: int = 0) -> int | None:
    """Find an exact period on the available sample, not a proof of periodicity."""

    usable = len(seq) - start
    if usable <= 1:
        return None
    for period in range(1, min(max_period, usable // 2) + 1):
        ok = True
        for i in range(start, len(seq) - period):
            if seq[i] != seq[i + period]:
                ok = False
                break
        if ok:
            return period
    return None


def local_cycle_report(p: int, exponents: int, modulus: int | None) -> str:
    if not is_prime(p):
        raise ValueError(f"{p} is not prime")
    values = [local_euler_coeff(p, e) for e in range(exponents)]
    shown_values: list[int]
    if modulus is None:
        shown_values = values
    else:
        shown_values = [v % modulus for v in values]
    period = find_sample_period(shown_values, max_period=max(1, exponents // 2))
    mode = "raw coefficients" if modulus is None else f"coefficients mod {modulus}"
    head = ", ".join(str(v) for v in shown_values[: min(exponents, 24)])
    if len(shown_values) > 24:
        head += ", ..."
    return "\n".join(
        [
            f"local Euler shadow for p={p}: {euler_shadow_type(p)}",
            f"mode: {mode}",
            f"first values by exponent e=0..: {head}",
            f"sample period: {period if period is not None else 'none found'}",
        ]
    )


def prime_type_cycle_report(count: int, max_period: int, skip_ramified: bool = True) -> str:
    primes = first_primes(count)
    types = [euler_shadow_type(p) for p in primes]
    start = 1 if skip_ramified else 0
    period = find_sample_period(types, max_period=max_period, start=start)
    split = types.count("S")
    inert = types.count("I")
    ramified = types.count("R")
    sample = "".join(types[:80])
    return "\n".join(
        [
            f"ordered rational-prime Euler shadow types for first {count} primes",
            f"counts: R={ramified}, S={split}, I={inert}",
            f"first 80 states: {sample}",
            f"tested periods up to {max_period}, start={start}",
            f"sample period: {period if period is not None else 'none found'}",
        ]
    )


def dedekind_coefficients(limit: int) -> list[int]:
    """a(n) for zeta_{Q(i)} = sum a(n)n^-s, using a(n)=sum_{d|n} chi_-4(d)."""

    coeffs = [0] * (limit + 1)
    for d in range(1, limit + 1):
        chi = chi_minus4(d)
        if chi == 0:
            continue
        for multiple in range(d, limit + 1, d):
            coeffs[multiple] += chi
    return coeffs[1:]


def coefficient_cycle_report(limit: int, max_period: int, modulus: int | None) -> str:
    coeffs = dedekind_coefficients(limit)
    if modulus is None:
        states = coeffs
        mode = "exact coefficients"
    else:
        states = [c % modulus for c in coeffs]
        mode = f"coefficients mod {modulus}"
    period = find_sample_period(states, max_period=max_period)
    head = ", ".join(str(v) for v in states[:40])
    if len(states) > 40:
        head += ", ..."
    return "\n".join(
        [
            f"Dedekind-zeta coefficient states a(n), n=1..{limit}",
            f"mode: {mode}",
            f"first states: {head}",
            f"tested periods up to {max_period}",
            f"sample period: {period if period is not None else 'none found'}",
        ]
    )


def default_suite() -> str:
    reports = [
        "=== Local Euler-factor exponent cycles ===",
        local_cycle_report(2, exponents=16, modulus=None),
        "",
        local_cycle_report(3, exponents=16, modulus=None),
        "",
        local_cycle_report(5, exponents=16, modulus=None),
        "",
        local_cycle_report(5, exponents=16, modulus=4),
        "",
        "=== Ordered prime-shadow type sequence ===",
        prime_type_cycle_report(count=10_000, max_period=1_000),
        "",
        "=== Global Dedekind coefficient states ===",
        coefficient_cycle_report(limit=2_000, max_period=200, modulus=None),
        "",
        coefficient_cycle_report(limit=2_000, max_period=200, modulus=4),
    ]
    return "\n".join(reports)


def main() -> int:
    parser = argparse.ArgumentParser(description="Probe finite cycles in Euler-factor reproduction states.")
    sub = parser.add_subparsers(dest="cmd")

    local = sub.add_parser("local", help="probe one rational Euler factor by exponent")
    local.add_argument("p", type=int)
    local.add_argument("--exponents", type=int, default=32)
    local.add_argument("--mod", type=int)

    types = sub.add_parser("types", help="probe ordered rational-prime shadow types")
    types.add_argument("--count", type=int, default=10_000)
    types.add_argument("--max-period", type=int, default=1_000)
    types.add_argument("--include-ramified", action="store_true")

    coeffs = sub.add_parser("coeffs", help="probe Dedekind coefficient states")
    coeffs.add_argument("--limit", type=int, default=2_000)
    coeffs.add_argument("--max-period", type=int, default=200)
    coeffs.add_argument("--mod", type=int)

    sub.add_parser("suite", help="run the default probe suite")

    args = parser.parse_args()
    if args.cmd in {None, "suite"}:
        print(default_suite())
    elif args.cmd == "local":
        print(local_cycle_report(args.p, args.exponents, args.mod))
    elif args.cmd == "types":
        print(prime_type_cycle_report(args.count, args.max_period, skip_ramified=not args.include_ramified))
    elif args.cmd == "coeffs":
        print(coefficient_cycle_report(args.limit, args.max_period, args.mod))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
