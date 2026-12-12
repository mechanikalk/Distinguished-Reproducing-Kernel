"""Deterministic page-20 decision for structured candidates and general inputs.

Run with python-flint, for example from this directory with
PYTHONPATH=runtime python3 prime_single_mode.py 105 1000000007

Mersenne numbers and 2^(2b)-2^b+1 use integer recurrences or modular powers.
The general fallback needs python-flint and grows exponentially in bit length.
It is intended for modest inputs.
"""

from argparse import ArgumentParser
from math import gcd, isqrt


def structured_primality(n: int) -> bool | None:
    """Return an exact decision for two recognized sparse forms, else None."""
    if n < 5:
        return n in (2, 3)
    p = n.bit_length()
    if n == (1 << p) - 1:
        residue = 4
        for _ in range(p - 2):
            residue = (residue * residue - 2) % n
        return residue == 0
    # For b >= 2 the bit length of 2^(2b)-2^b+1 is 2b.
    b = p // 2
    t = 1 << b
    if n == (t - 1) * t + 1:
        if b % 2:
            return False  # divisible by three
        return pow(t + 1, (n - 1) // 2, n) == n - 1
    return None


def factorial_frequency(n: int) -> int:
    """Return (s²)! mod n for s = floor(n**(1/4)) + 1, using only integers."""
    if n < 5:
        raise ValueError("the block cutoff requires n >= 5")
    s = isqrt(isqrt(n)) + 1
    from flint import fmpz_mod_poly_ctx

    x = fmpz_mod_poly_ctx(n).gen()

    def block(lo, hi):
        # Balanced product tree for B(X) = (X+1)...(X+s) over Z/nZ.
        if hi - lo == 1:
            return x + lo
        mid = (lo + hi) // 2
        return block(lo, mid) * block(mid, hi)

    polynomial = block(1, s + 1)
    values = polynomial.multipoint_evaluate([s * j for j in range(s)])
    residue = 1
    for value in values:
        residue = (residue * int(value)) % n
    return residue


def is_prime(n: int) -> bool:
    """Decide the single-mode condition without computing any complex values."""
    answer = structured_primality(n)
    if answer is not None:
        return answer
    if n % 2 == 0:
        return False
    # A zero residue is possible for composites, in which case gcd(n, 0) = n.
    return gcd(n, factorial_frequency(n)) == 1


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("numbers", type=int, nargs="+")
    for value in parser.parse_args().numbers:
        print(value, "prime" if is_prime(value) else "composite" if value > 1 else "neither")
