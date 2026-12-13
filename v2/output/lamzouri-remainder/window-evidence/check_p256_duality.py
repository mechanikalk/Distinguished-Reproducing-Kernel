"""Independent exact checks for the chord difference and the two elliptic factors.

No dependencies beyond Python 3.9+. Only small fields are exhaustively enumerated.
The P-256 checks are direct evaluations at specified abscissas.
"""

from math import gcd, isqrt


def character(x, p):
    return (pow(x, (p - 1) // 2, p) + 1) % p - 1


def cubic(x, b):
    return x**3 - 3 * x + b


def chord_difference(x, p, b):
    d = 3 * (4 - x * x)
    if d % p == 0:
        raise ValueError("The chord difference has a pole at this x")
    return (x**3 + 4 * b) * pow(d, -1, p) % p


def check_one(x, p, b):
    r = chord_difference(x, p, b)
    f = cubic(x, b)
    assert (3 * (4 - x * x) * cubic(r, b) - (2 * r + x)**2 * f) % p == 0
    s = character(f, p)
    h = character(x * x - 4, p)
    out = character(cubic(r, b), p)
    assert out == h * s and r != x
    return s, h, out


def check_parameters():
    p = 2**256 - 2**224 + 2**192 + 2**96 - 1
    b = 41058363725152142129326129780047268409114441015993725554835256314039467401291
    n = 115792089210356248762697446949407573529996955224135760342422259061068512044369
    t = p + 1 - n
    assert p % 12 == 7 and gcd(n, p + 1 + t) == 1
    assert character(b - 2, p) == character(b + 2, p) == -1
    print("P-256  x    input   split   output")
    for x, expected in [(6, (1, 1, 1)), (8, (1, -1, -1)),
                        (3, (-1, 1, -1)), (488, (-1, -1, 1))]:
        row = check_one(x, p, b)
        assert row == expected
        print(f"    {x:5d}    {row[0]:+d}      {row[1]:+d}      {row[2]:+d}")


def check_small_fields(limit=500):
    # The two offset signs and a root-free cubic are part of the hypotheses.
    fields = curves = tested = 0
    for p in range(7, limit, 12):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        chars = [character(x, p) for x in range(p)]
        checked_here = 0
        for b in range(p):
            if chars[b - 2] != -1 or chars[(b + 2) % p] != -1:
                continue
            e = [chars[cubic(x, b) % p] for x in range(p)]
            if 0 in e:
                continue
            t = -sum(e)
            tb = -sum(chars[(x**3 + b * x**2 + x) % p] for x in range(p))
            s_cover = sum(chars[(z**7 + b * z**4 + z) % p] for z in range(p))
            s_joint = sum(e[x] * chars[(x**2 - 4) % p] for x in range(p))
            assert s_cover == -2 * t - tb and s_joint == -t - tb
            counts = {(a, c): 0 for a in (-1, 1) for c in (-1, 1)}
            for x in range(p):
                if x in (2, p - 2):
                    continue
                a, _, c = check_one(x, p, b)
                counts[a, c] += 1
                tested += 1
            assert 4 * counts[1, 1] == p - 1 - 2 * t - tb
            assert 4 * counts[1, -1] == p + 1 + tb
            assert 4 * counts[-1, 1] == p - 3 - tb
            assert 4 * counts[-1, -1] == p - 5 + 2 * t + tb
            assert counts[1, -1] + counts[-1, 1] == (p - 1) // 2
            curves += 1
            checked_here += 1
        fields += int(checked_here > 0)
    print(f"Small-field checks passed for {fields} fields, {curves} curves, {tested} nonpole inputs")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    check_parameters()
    check_small_fields()
