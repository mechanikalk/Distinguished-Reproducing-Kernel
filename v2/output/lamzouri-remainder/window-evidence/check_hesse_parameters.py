"""Check the Hesse parameters of the P-256 j-invariant over F_p.

Run with Python 3.8 or later. The only inputs are the published field
prime and cubic coefficient. All calculations are in F_p or F_p[T].
Polynomials are lists of coefficients in ascending order, with [] for 0.
"""


P = 115792089210356248762697446949407573530086143415290314195533631308867097853951
B = 41058363725152142129326129780047268409114441015993725554835256314039467401291


def reduced(coeffs):
    out = [c % P for c in coeffs]
    while out and out[-1] == 0:
        out.pop()
    return out


def add(f, g):
    out = [0] * max(len(f), len(g))
    for h in (f, g):
        for i, c in enumerate(h):
            out[i] += c
    return reduced(out)


def mul(f, g):
    out = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i + j] += a * b
    return reduced(out)


def remainder(f, g):
    inv = pow(g[-1], -1, P)
    f = reduced(f)
    while len(f) >= len(g):
        shift = len(f) - len(g)
        f = add(f, [0] * shift + mul([-f[-1] * inv], g))
    return f


def monic_gcd(f, g):
    while g:
        f, g = g, remainder(f, g)
    return mul(f, [pow(f[-1], -1, P)]) if f else []


def rational_part(f):
    """gcd(f, T^p - T) counts distinct finite rational roots by degree."""
    r = [1]
    for bit in bin(P)[2:]:
        r = remainder(mul(r, r), f)
        if bit == "1":
            r = remainder([0] + r, f)
    return monic_gcd(f, add(r, [0, -1]))


def check():
    # H + T F, in the normalization of PrimeK3Hesse.lean.
    a = reduced([729 - 243*B**2, -162*B, -162, -18*B, -3])
    b = reduced([6561*B - 1458*B**3, 8748 - 1458*B**2, 1215*B,
                 270*B**2, 135*B, 36, B])
    a3, b2 = mul(a, mul(a, a)), mul(b, b)
    bad = reduced([-243, -108*B, -54, 0, 1])
    disc = mul([-16], add(mul([4], a3), mul([27], b2)))
    disc_e = 432 * (4 - B**2) % P
    assert disc_e != 0
    assert disc == mul([disc_e], mul(bad, mul(bad, bad)))

    # Cross-multiply j(a,b) = j(-3,B). The original parameter infinity
    # is separate. All roots of this finite equation are smooth.
    f = add(mul([B**2], a3), mul([27], b2))
    assert len(f) - 1 == 11 and monic_gcd(f, disc) == [1]
    g = rational_part(f)
    assert len(g) - 1 == 2 and g[-1] == 1
    assert not remainder(f, g)
    # g(0) is the product of its two roots. Its nonsquare character
    # forces exactly one of their negatives to be a square.
    assert pow(g[0], (P - 1) // 2, P) == P - 1

    # Independent count after the quadratic base change T = -m^2.
    slopes = [0] * (2*len(f) - 1)
    for i, c in enumerate(f):
        slopes[2*i] = (-1)**i * c
    h = rational_part(reduced(slopes))
    assert len(h) - 1 == 2 and h[1] == 0 and h[0] != 0
    assert not remainder(g, [-h[0], 1])
    print("The discriminant identity holds and all same-j members are smooth.")
    print("The same-j equation has degree 11 and exactly two finite rational roots.")
    print("Their product is a nonsquare. Exactly one admits rational slopes.")
    print("The slope equation has two finite rational roots, opposite in sign.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are enabled.")
    check()
