"""Compare both complete procedures with the same FLINT polynomial engine.

The reference follows PRIMES is in P, including base-two logarithms and
the least eligible modulus. The other procedure mirrors pairedPrime.
This benchmark is independent of the Lean proof and can use a different
arithmetic backend. Run with python-flint installed.
"""

from math import gcd, isqrt
from statistics import median
from time import perf_counter_ns

from benchmark_reduced_aks import arb, congruence_test, flint, floor_certified, fmpz


def power_free(n):
    bits = n.bit_length()
    for k in range(2, bits + 1):
        lo, hi = 0, n + 1
        for _ in range(bits):
            mid = (lo + hi) // 2
            if mid**k <= n:
                lo = mid
            else:
                hi = mid
        if lo**k == n:
            return False
    return True


def passes(n, r, d):
    if gcd(n, r) != 1:
        return False
    a, u = n % r, 1
    for _ in range(d):
        u = u * a % r
        if u == 1:
            return False
    return True


def first_passing(n, d):
    r = 2
    while not passes(n, r, d):
        r += 1
    return r


def phi(r):
    return sum(gcd(i, r) == 1 for i in range(r))


def shifts(bits, r):
    return (bits * isqrt(phi(r)) + 2) // 4 + 1


def choose(n):
    bits = n.bit_length()
    d = (bits - 1) ** 2
    best = r = first_passing(n, d)

    def weight(t):
        return shifts(bits, t) * t**2

    while not passes(n, r, bits**2) and (r + 1)**2 <= weight(best):
        r += 1
        if passes(n, r, d) and weight(r) < weight(best):
            best = r
    return best, r


def decide(n, paired):
    if n < 2:
        return False, 0, 0
    b = n.bit_length()
    if paired:
        if b < 7:
            return all(n % i for i in range(2, isqrt(n) + 1)), 0, 0
        if n % 2 == 0 or pow(2, n - 1, n) != 1:
            return False, 0, 0
        early = (b - 1)**2
        if any(n % i == 0 for i in range(2, min(early, isqrt(n)) + 1)):
            return False, 0, 0
        if isqrt(n) <= early:
            return True, 0, 0
    if not power_free(n):
        return False, 0, 0
    if paired:
        r, _ = choose(n)
        s = shifts(b, r)
        bound = max(r, s**2)
        if any(n % i == 0 for i in range(2, min(bound, isqrt(n)) + 1)):
            return False, r, 0
        if isqrt(n) <= bound:
            return True, r, 0
    else:
        log_n = arb(n).log() / arb(2).log()
        r = first_passing(n, floor_certified(log_n**2))
        if any(1 < gcd(n, i) < n for i in range(2, r + 1)):
            return False, r, 0
        if n <= r:
            return True, r, 0
        s = floor_certified(log_n * arb(phi(r)).sqrt())
    test = congruence_test(n, r)
    for i in range(1, s + 1):
        if not test(i):
            return False, r, i
    return True, r, s


def run(n):
    actual = bool(fmpz(n).is_prime())
    timings = {False: [], True: []}
    for i in range(3):
        for paired in ([True, False] if i % 2 else [False, True]):
            start = perf_counter_ns()
            answer, r, count = decide(n, paired)
            elapsed = perf_counter_ns() - start
            if answer != actual:
                raise AssertionError((n, answer, r, count))
            if i == 0:
                print(f"n={n} paired={paired} prime={answer} r={r} checks={count}")
            timings[paired].append(elapsed / 1_000_000)
    for paired, times in timings.items():
        print(f"  paired={paired} ms={[round(t, 3) for t in times]} median_ms={median(times):.3f}")
    print(f"  ratio={median(timings[False]) / median(timings[True]):.3f}x")


if __name__ == "__main__":
    flint.ctx.threads = 1
    flint.ctx.prec = 128
    for fixture in (17_179_869_209, 10_002_200_057, 3_215_031_751):
        run(fixture)
