#!/usr/bin/env python3
"""Playground for the CH2 prime equation.

The manuscript-level equation is:

    Prime_CH2(x)
      <=> pi_K(x) != [1]
          and #{([a],[b]) in M_K^2 : pi_K(x) = [a][b]} = 2.

This script exercises the projected denominator equation in the complete
Gaussian denominator monoid

    M_K = (Z[i] \\ {0}) / Z[i]^x.

The numerator-gap fiber is not modeled here; this is intentionally the layer
after denominator projection, where prime status is gap-invariant.
"""

from __future__ import annotations

import argparse
import math
from dataclasses import dataclass


Gaussian = tuple[int, int]
UNIT_CLASS: Gaussian = (1, 0)
UNITS: tuple[Gaussian, ...] = ((1, 0), (-1, 0), (0, 1), (0, -1))


def add(z: Gaussian, w: Gaussian) -> Gaussian:
    return (z[0] + w[0], z[1] + w[1])


def mul(z: Gaussian, w: Gaussian) -> Gaussian:
    a, b = z
    c, d = w
    return (a * c - b * d, a * d + b * c)


def conj(z: Gaussian) -> Gaussian:
    return (z[0], -z[1])


def norm(z: Gaussian) -> int:
    return z[0] * z[0] + z[1] * z[1]


def unit_multiples(z: Gaussian) -> list[Gaussian]:
    return [mul(u, z) for u in UNITS]


def canonical(z: Gaussian) -> Gaussian:
    """Canonical representative for a Gaussian class modulo units.

    We choose a representative in the right half-plane, preferring nonnegative
    imaginary part.  This is only for display and deterministic ordering.
    """

    if z == (0, 0):
        raise ValueError("zero has no class in the denominator monoid")

    candidates = unit_multiples(z)
    preferred = [w for w in candidates if w[0] > 0 and w[1] >= 0]
    if preferred:
        return min(preferred, key=lambda w: (norm(w), w[0], w[1]))

    right_half = [w for w in candidates if w[0] > 0]
    if right_half:
        return min(right_half, key=lambda w: (norm(w), abs(w[1]), w[0], w[1]))

    upper_axis = [w for w in candidates if w[0] == 0 and w[1] > 0]
    if upper_axis:
        return min(upper_axis, key=lambda w: w[1])

    return min(candidates, key=lambda w: (norm(w), w[0], w[1]))


def divides(q: Gaussian, a: Gaussian) -> bool:
    return quotient(q, a) is not None


def quotient(q: Gaussian, a: Gaussian) -> Gaussian | None:
    """Return q/a if it is a Gaussian integer, otherwise None."""

    n = norm(a)
    if n == 0:
        return None
    x, y = q
    r, s = a
    real_num = x * r + y * s
    imag_num = y * r - x * s
    if real_num % n or imag_num % n:
        return None
    return (real_num // n, imag_num // n)


def format_gaussian(z: Gaussian) -> str:
    a, b = z
    if b == 0:
        return str(a)
    if a == 0:
        if b == 1:
            return "i"
        if b == -1:
            return "-i"
        return f"{b}i"
    sign = "+" if b > 0 else "-"
    coeff = "" if abs(b) == 1 else str(abs(b))
    return f"{a}{sign}{coeff}i"


def format_class(z: Gaussian) -> str:
    return f"[{format_gaussian(canonical(z))}]"


def parse_gaussian(text: str) -> Gaussian:
    s = text.strip().replace(" ", "").replace("j", "i")
    if "," in s:
        a, b = s.split(",", 1)
        return (int(a), int(b))
    if s in {"i", "+i"}:
        return (0, 1)
    if s == "-i":
        return (0, -1)
    if "i" not in s:
        return (int(s), 0)
    if not s.endswith("i"):
        raise ValueError(f"cannot parse Gaussian integer: {text!r}")

    body = s[:-1]
    if body in {"", "+"}:
        return (0, 1)
    if body == "-":
        return (0, -1)

    split = max(body.rfind("+", 1), body.rfind("-", 1))
    if split == -1:
        real = 0
        imag_text = body
    else:
        real = int(body[:split])
        imag_text = body[split:]

    if imag_text in {"", "+"}:
        imag = 1
    elif imag_text == "-":
        imag = -1
    else:
        imag = int(imag_text)
    return (real, imag)


def class_factor_pairs(q: Gaussian) -> list[tuple[Gaussian, Gaussian]]:
    """Ordered factor pairs [a][b] = [q] in the unit quotient."""

    q = canonical(q)
    max_coord = math.isqrt(norm(q))
    pairs: set[tuple[Gaussian, Gaussian]] = set()

    for a_real in range(-max_coord, max_coord + 1):
        for a_imag in range(-max_coord, max_coord + 1):
            a = (a_real, a_imag)
            if a == (0, 0):
                continue
            b = quotient(q, a)
            if b is None or b == (0, 0):
                continue
            pairs.add((canonical(a), canonical(b)))

    return sorted(pairs, key=lambda pair: (norm(pair[0]), pair[0], norm(pair[1]), pair[1]))


def tau_g(q: Gaussian) -> int:
    return len(class_factor_pairs(q))


def prime_g(q: Gaussian) -> bool:
    q = canonical(q)
    return q != UNIT_CLASS and tau_g(q) == 2


def is_rational_prime(n: int) -> bool:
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


def rational_prime_at_trial(index: int) -> int:
    if index < 1:
        raise ValueError("index must be positive")
    found = 0
    n = 1
    while found < index:
        n += 1
        if is_rational_prime(n):
            found += 1
    return n


def nth_prime_upper_bound(index: int) -> int:
    """Safe practical upper bound for the nth rational prime."""

    small = [2, 3, 5, 7, 11]
    if index < 1:
        raise ValueError("index must be positive")
    if index <= len(small):
        return small[index - 1]

    n = float(index)
    # Rosser-Schoenfeld/Dusart-style practical bound for n >= 6, padded to
    # make the playground robust without fussing over endpoint constants.
    bound = n * (math.log(n) + math.log(math.log(n)))
    return int(bound * 1.10) + 16


def rational_sieve(limit: int) -> bytearray:
    """Return a bytearray whose true entries are rational primes <= limit."""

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


def rational_prime_at_sieve(index: int) -> int:
    """Return the nth rational prime by sieving the projected shadow."""

    if index < 1:
        raise ValueError("index must be positive")

    limit = nth_prime_upper_bound(index)
    while True:
        sieve = rational_sieve(limit)
        count = 0
        for n, is_prime in enumerate(sieve):
            if is_prime:
                count += 1
                if count == index:
                    return n
        # The padded bound should not miss, but doubling keeps the function
        # correct if the bound is changed or used outside its intended range.
        limit *= 2


def rational_prime_at(index: int) -> int:
    return rational_prime_at_sieve(index)


def split_shadow_reps(p: int) -> list[Gaussian]:
    reps: set[Gaussian] = set()
    limit = math.isqrt(p)
    for a in range(0, limit + 1):
        b2 = p - a * a
        b = math.isqrt(b2)
        if b * b == b2 and (a, b) != (0, 0):
            if a != 0 and b != 0:
                reps.add(canonical((a, b)))
                reps.add(canonical((a, -b)))
            else:
                reps.add(canonical((a, b)))
    return sorted(reps, key=lambda z: (z[0], z[1]))


@dataclass(frozen=True)
class RationalShadow:
    p: int
    case: str
    gaussian_classes: tuple[Gaussian, ...]
    euler_factor: str


def rational_shadow(p: int) -> RationalShadow:
    if not is_rational_prime(p):
        raise ValueError(f"{p} is not an ordinary rational prime")
    if p == 2:
        return RationalShadow(2, "ramified", (canonical((1, 1)),), "(1 - 2^(-s))^(-1)")
    if p % 4 == 1:
        reps = tuple(split_shadow_reps(p))
        return RationalShadow(p, "split", reps, f"(1 - {p}^(-s))^(-2)")
    return RationalShadow(p, "inert", (canonical((p, 0)),), f"(1 - {p}^(-2s))^(-1)")


def gaussian_prime_classes(count: int) -> list[Gaussian]:
    if count < 1:
        raise ValueError("count must be positive")

    radius = 2
    while True:
        classes: set[Gaussian] = set()
        for a in range(-radius, radius + 1):
            for b in range(-radius, radius + 1):
                if (a, b) != (0, 0):
                    classes.add(canonical((a, b)))
        primes = sorted(
            [q for q in classes if prime_g(q)],
            key=lambda z: (norm(z), z[0], z[1]),
        )
        if len(primes) >= count:
            return primes[:count]
        radius *= 2


def describe_gaussian(q: Gaussian) -> str:
    q = canonical(q)
    pairs = class_factor_pairs(q)
    lines = [
        f"Gaussian denominator class: {format_class(q)}",
        f"Norm N(q): {norm(q)}",
        f"tau_G([q]): {len(pairs)}",
        f"Prime_G([q]): {prime_g(q)}",
        "Factor pairs [a][b] = [q]:",
    ]
    for a, b in pairs:
        lines.append(f"  {format_class(a)} * {format_class(b)}")

    if prime_g(q):
        shadow = gaussian_to_rational_shadow(q)
        if shadow:
            lines.append(f"Rational shadow: p={shadow.p} ({shadow.case})")
            lines.append(f"Euler factor: {shadow.euler_factor}")
    return "\n".join(lines)


def gaussian_to_rational_shadow(q: Gaussian) -> RationalShadow | None:
    q = canonical(q)
    n = norm(q)
    if is_rational_prime(n):
        return rational_shadow(n)
    root = math.isqrt(n)
    if root * root == n and is_rational_prime(root) and root % 4 == 3:
        return rational_shadow(root)
    return None


def describe_rational_prime(index: int) -> str:
    p = rational_prime_at(index)
    shadow = rational_shadow(p)
    classes = ", ".join(format_class(q) for q in shadow.gaussian_classes)
    return "\n".join(
        [
            f"{index}th ordinary rational prime: {p}",
            "Enumeration method: projected rational sieve",
            f"CH2/Gaussian shadow case: {shadow.case}",
            f"Gaussian prime class(es) above it: {classes}",
            f"Euler shadow: {shadow.euler_factor}",
        ]
    )


def describe_gaussian_prime(index: int) -> str:
    q = gaussian_prime_classes(index)[index - 1]
    lines = [
        f"{index}th Gaussian prime node by (norm, representative): {format_class(q)}",
        f"Norm N(q): {norm(q)}",
        f"tau_G([q]): {tau_g(q)}",
    ]
    shadow = gaussian_to_rational_shadow(q)
    if shadow:
        lines.append(f"Rational shadow: p={shadow.p} ({shadow.case})")
    return "\n".join(lines)


def repl() -> None:
    print("CH2 prime equation playground")
    print("Commands: nth-rational N | nth-rational-trial N | nth-gaussian N | tau Q | shadow P | list-gaussian N | quit")
    while True:
        try:
            raw = input("ch2-prime> ").strip()
        except EOFError:
            print()
            return
        if not raw:
            continue
        if raw in {"q", "quit", "exit"}:
            return
        parts = raw.split()
        try:
            if parts[0] == "nth-rational" and len(parts) == 2:
                print(describe_rational_prime(int(parts[1])))
            elif parts[0] == "nth-rational-trial" and len(parts) == 2:
                n = int(parts[1])
                p = rational_prime_at_trial(n)
                print(f"{n}th ordinary rational prime by trial division: {p}")
            elif parts[0] == "nth-gaussian" and len(parts) == 2:
                print(describe_gaussian_prime(int(parts[1])))
            elif parts[0] in {"tau", "classify"} and len(parts) == 2:
                print(describe_gaussian(parse_gaussian(parts[1])))
            elif parts[0] == "shadow" and len(parts) == 2:
                shadow = rational_shadow(int(parts[1]))
                classes = ", ".join(format_class(q) for q in shadow.gaussian_classes)
                print(f"p={shadow.p}: {shadow.case}; classes {classes}; {shadow.euler_factor}")
            elif parts[0] == "list-gaussian" and len(parts) == 2:
                for i, q in enumerate(gaussian_prime_classes(int(parts[1])), 1):
                    print(f"{i:>3}. {format_class(q):>8}  N={norm(q)}")
            else:
                print("Unknown command or wrong arity.")
        except Exception as exc:  # keep the playground forgiving
            print(f"error: {exc}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Exercise the CH2/Gaussian prime equation.")
    parser.add_argument("--nth-rational", type=int, help="show the nth ordinary rational prime and its Gaussian shadow")
    parser.add_argument("--nth-rational-trial", type=int, help="show the nth ordinary rational prime by slow trial division")
    parser.add_argument("--nth-gaussian", type=int, help="show the nth Gaussian prime node under the script ordering")
    parser.add_argument("--list-gaussian", type=int, help="list the first N Gaussian prime nodes")
    parser.add_argument("--tau", help="compute tau_G and factor pairs for a Gaussian integer, e.g. 3+2i or 3,2")
    parser.add_argument("--shadow", type=int, help="show the Gaussian shadow of an ordinary rational prime")
    parser.add_argument("--repl", action="store_true", help="start an interactive playground")
    args = parser.parse_args(argv)

    did_anything = False
    if args.nth_rational is not None:
        print(describe_rational_prime(args.nth_rational))
        did_anything = True
    if args.nth_rational_trial is not None:
        n = args.nth_rational_trial
        print(f"{n}th ordinary rational prime by trial division: {rational_prime_at_trial(n)}")
        did_anything = True
    if args.nth_gaussian is not None:
        print(describe_gaussian_prime(args.nth_gaussian))
        did_anything = True
    if args.list_gaussian is not None:
        for i, q in enumerate(gaussian_prime_classes(args.list_gaussian), 1):
            print(f"{i:>3}. {format_class(q):>8}  N={norm(q)}")
        did_anything = True
    if args.tau is not None:
        print(describe_gaussian(parse_gaussian(args.tau)))
        did_anything = True
    if args.shadow is not None:
        shadow = rational_shadow(args.shadow)
        classes = ", ".join(format_class(q) for q in shadow.gaussian_classes)
        print(f"p={shadow.p}: {shadow.case}; classes {classes}; {shadow.euler_factor}")
        did_anything = True
    if args.repl:
        repl()
        did_anything = True

    if not did_anything:
        parser.print_help()
        print("\nExamples:")
        print("  python3 papers/prime-equation/scripts/ch2_prime_equation.py --nth-rational 10")
        print("  python3 papers/prime-equation/scripts/ch2_prime_equation.py --nth-gaussian 10")
        print("  python3 papers/prime-equation/scripts/ch2_prime_equation.py --tau 1+i")
        print("  python3 papers/prime-equation/scripts/ch2_prime_equation.py --repl")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
