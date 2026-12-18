"""Exact checks of the external coordinates using pairs of rationals."""
from fractions import Fraction as F

zero, one = (F(0), F(0)), (F(1), F(0))


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[0], -a[1]


def star(a):
    return a[0], -a[1]


def mul(a, b, r=1):
    # Coordinate j satisfies j² = -r.
    return a[0]*b[0] - r*a[1]*b[1], a[0]*b[1] + a[1]*b[0]


def norm(a, r=1):
    return mul(a, star(a), r)[0]


def inv(a, r=1):
    if a == zero:
        return zero
    return tuple(c/norm(a, r) for c in star(a))


def cells(z, r=1):
    def cube(x):
        return mul(x, mul(x, x, r), r)
    return cube(plus(one, z)), inv(cube(plus(one, neg(z))), r)


def check(d):
    b = star(d)
    h, j = plus(d, b), plus(d, neg(b))
    z, m = mul(d, d), norm(d)
    assert star(h) == h and star(j) == neg(j)
    assert norm(h) + norm(j) == 4*m
    gap = plus(z, neg(star(z)))
    assert mul(j, h) == gap and norm(gap) == norm(j)*norm(h)
    compact, partner = cells(z)
    rev = cells(star(z))
    assert rev == (star(compact), star(partner))
    total = plus(compact, inv(partner))
    assert total == plus((2, 0), mul((6, 0), mul(z, z)))
    assert plus(total, neg(star(total))) == mul((6*(norm(h)-2*m), 0), gap)
    if norm(h) < 4 and m >= 2:
        assert j != zero and norm(h) < 2*m
        assert ((compact, partner) == rev) == (h == zero)
        assert (star(total) == total) == (h == zero)
        return 1
    return 0


if __name__ == "__main__":
    count = sum(check((F(a, 8), F(b, 4))) for a in range(-8, 9) for b in range(-36, 37))
    assert check((F(1, 2), F(8))) and check((F(0), F(8)))
    assert cells(one)[1] == zero
    # Same radius in the strip, different outcomes. Neither is asserted to be a zero.
    x, y = (F(1, 2), F(156, 25)), (F(0), F(313, 50))
    assert norm(x) == norm(y) > 15 and check(x) and check(y)
    assert cells(mul(x, x)) != cells(star(mul(x, x)))
    assert cells(mul(y, y)) == cells(star(mul(y, y)))
    # Exceptional pair in the quadratic field with j² = -3.
    u = (F(0), F(1))
    assert norm(u, 3) == 3
    assert cells(u, 3) == cells(star(u), 3) == ((-8, 0), (F(-1, 8), 0))
    assert cells(plus(u, u), 3) != cells(neg(plus(u, u)), 3)
    print(f"Checked 1241 centered scalars, {count} in range, equal-radius pair, pole and exceptional pair.")
