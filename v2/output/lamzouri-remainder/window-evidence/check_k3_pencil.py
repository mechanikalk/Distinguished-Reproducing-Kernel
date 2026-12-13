"""Exhaustive point-count checks for the slope pencil over small prime fields.

Run with Python 3.8 or later. All checks use fields with 5 < p <= 100
and p congruent to 1 modulo 3. No external packages are needed.
"""

from math import isqrt


def discriminant(m, c, b):
    """Discriminant in x of x^3 - 3x + b - (mx+c)^2."""
    a, d, e = -m*m, -3-2*m*c, b-c*c
    return a*a*d*d - 4*d**3 - 4*a**3*e - 27*e*e + 18*a*d*e


def check():
    fields = pencils = finite = excluded = singular = 0
    for p in range(7, 101, 6):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        fields += 1
        # 1 + chi[a] counts solutions of y^2 = a, including the case a = 0.
        chi = [-1] * p
        for y in range(p):
            chi[y*y % p] += 1
        assert chi[-27 % p] == 1  # two rational points at infinity on each quartic
        for b in range(p):
            if (b*b - 4) % p == 0:
                continue
            e = p + 1 + sum(chi[(x**3 - 3*x + b) % p] for x in range(p))
            bad = {m for m in range(p) if (m**8 - 54*m**4 + 108*b*m*m - 243) % p == 0}
            if e % 3 == 0:
                # Separately test the exceptional directions against rational
                # flex tangents, using the triple-root condition 3x = m^2.
                flex = set()
                for y in range(1, p):
                    inv = pow(2*y, -1, p)
                    for x in range(p):
                        if (x**3 - 3*x + b - y*y) % p == 0:
                            m = 3*(x*x-1)*inv % p
                            if (3*x - m*m) % p == 0:
                                flex.add(m)
                assert bad == flex and len(bad) in (2, 8), (p, b, bad, flex)
                excluded += 1
                singular += len(bad)
                continue
            assert not bad, (p, b, bad)
            companion = p + 1 + sum(chi[(u**3 + b*u*u + u) % p] for u in range(p))
            c0 = p + 1 + sum(chi[(z**7 + b*z**4 + z) % p] for z in range(p))
            t, tb = p + 1 - e, p + 1 - companion
            assert c0 == p + 1 - 2*t - tb, (p, b, c0, e, companion)
            orders = []
            for m in range(p):
                n = p + 2 + sum(chi[discriminant(m, c, b) % p] for c in range(p))
                assert n % 3 == e % 3 and (p + 1 - n)**2 <= 4*p, (p, b, m, n)
                orders.append(n)
            assert orders[0] == companion, (p, b, orders[0], companion)
            orders.append(e)  # the vertical direction
            assert sum(orders) == (p + 1)**2 + t*t, (p, b, sum(orders), t)
            assert sum(p + 1 - n for n in orders) == -t*t, (p, b, t)
            pencils += 1
            finite += p
    print(f"Passed over {fields} fields for {pencils} pencils with all rational fibers smooth.")
    print(f"Checked {finite} finite and {pencils} vertical fibers, {finite+pencils} total.")
    print(f"Separately matched {singular} bad directions to flexes in {excluded} excluded pencils.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are enabled.")
    check()
