"""Exact finite checks for Gaussian certificates and polar intercepts.

Run with python3 -B check_polar.py. The samples exercise the graph formulas
and the strict boundary in NativePolarCodeBounds. The Lean comparison
theorems cover arbitrary expressions, certificates and points.
"""
from fractions import Fraction
from itertools import product
from pathlib import Path
from typing import NamedTuple
import re

HERE = Path(__file__).resolve().parent


def require(ok, details):
    if not ok:
        raise ValueError(details)


class Code(NamedTuple):
    re: int
    im: int
    den: int

    @property
    def D(self):
        return self.den + 1

    def value(self):
        return Fraction(self.re, self.D), Fraction(self.im, self.D)

    def same(self, other):
        return (self.re * other.D == other.re * self.D
                and self.im * other.D == other.im * self.D)

    def near(self, other, n):
        x = self.re * other.D - other.re * self.D
        y = self.im * other.D - other.im * self.D
        q = self.D * other.D
        return (x*x + y*y) * (n + 1) < q*q


LEAVES = {"zero": Code(0, 0, 0), "one": Code(1, 0, 0), "imag": Code(0, 1, 0)}


def code_mul(x, y):
    return Code(x.re*y.re - x.im*y.im, x.re*y.im + x.im*y.re, x.D*y.D - 1)


def code_eval(term):
    """Construct one integer witness per defined node. Keep unreduced products."""
    if isinstance(term, str):
        return LEAVES[term]
    op, *args = term
    values = [code_eval(t) for t in args]
    if None in values:
        return None
    x = values[0]
    if op == "neg":
        return Code(-x.re, -x.im, x.den)
    if op == "inv":
        if x.same(LEAVES["zero"]):
            return None
        y = Code(x.re*x.D, -x.im*x.D, x.re*x.re + x.im*x.im - 1)
        require(code_mul(x, y).same(LEAVES["one"]), ("inverse", x, y))
        return y
    y = values[1]
    if op == "add":
        return Code(x.re*y.D + y.re*x.D, x.im*y.D + y.im*x.D, x.D*y.D - 1)
    if op == "mul":
        return code_mul(x, y)
    raise ValueError(op)


def conj(a):
    return a[0], -a[1]


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[0], -a[1]


def times(a, b):
    return a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0]


def inverse(a):
    norm = times(a, conj(a))[0]
    if norm == 0:
        return None
    return a[0] / norm, -a[1] / norm


def fraction_eval(term):
    """An independent interpretation in pairs of exact fractions."""
    if isinstance(term, str):
        return Fraction(term == "one"), Fraction(term == "imag")
    op, *args = term
    values = [fraction_eval(t) for t in args]
    if None in values:
        return None
    return {"add": plus, "neg": neg, "mul": times, "inv": inverse}[op](*values)


def check_terms():
    terms = list(LEAVES)
    for _ in range(2):
        terms = (list(LEAVES)
                 + list(product(("neg", "inv"), terms))
                 + list(product(("add", "mul"), terms, terms)))
    unit = ("add", "one", "imag")
    terms += [("inv", ("add", unit, ("neg", unit))),
              ("mul", ("inv", unit), ("neg", ("inv", unit))),
              ("inv", ("add", ("inv", unit), "imag"))]
    rejected = 0
    for t in terms:
        c, v = code_eval(t), fraction_eval(t)
        require((c is None) == (v is None), ("domain", t, c, v))
        if c is None:
            rejected += 1
            continue
        require(c.den >= 0 and c.value() == v, ("evaluation", t, c, v))
        double = Code(2*c.re, 2*c.im, 2*c.D - 1)
        require(c.same(double) and double.value() == v, ("same", t, c))
        require(not c.same(Code(c.re, c.im+1, c.den)), ("perturbation", t, c))
    require(0 < rejected < len(terms), "undefined inverse cases missing")
    print(f"PASS  {len(terms)} expressions, including {rejected} undefined by zero inversion")


def check_near():
    # Include the signed, unequal-denominator examples from the Lean test.
    source = (HERE / "NativePolarCodeBounds.lean").read_text()
    checks = source.split("theorem near_checks :", 1)[1].split(":= by", 1)[0]
    cases = re.findall(r"(¬ )?Near ⟨([^⟩]+)⟩ ⟨([^⟩]+)⟩ (\d+)", checks)
    require(len(cases) == 3, "unexpected near_checks examples")
    for negative, left, right, n in cases:
        c, d = [Code(*map(int, v.split(","))) for v in (left, right)]
        require(c.near(d, int(n)) == (not negative), ("near_checks", c, d, n))
    codes = [Code(*t) for t in product(range(-2, 3), range(-2, 3), range(4))]
    codes += [Code(10**35+1, -10**35, 10**35-1), Code(1, -1, 0)]
    radii = [(n, Fraction(1, n+1)) for n in (0, 1, 2, 3, 8, 15, 99, 10**70-1)]
    hits = boundary = 0
    for c, d in product(codes, repeat=2):
        a, b = c.value(), d.value()
        dist = (a[0]-b[0])**2 + (a[1]-b[1])**2
        require(c.same(d) == (dist == 0), ("same", c, d))
        for n, radius in radii:
            require(c.near(d, n) == (dist < radius), ("near", c, d, n))
            hits += 1
            boundary += dist == radius
    require(boundary > 0, "strict boundary untested")
    print(f"PASS  {hits} exact squared-distance tests, including {boundary} strict boundaries")


def check_intercepts():
    # For a column (c,d) with both entries nonzero choose b freely, then
    # solve the polar equation for a independently of the two intercepts.
    zero, one = LEAVES["zero"].value(), LEAVES["one"].value()
    values = [Code(*t).value() for t in
              [(1, 0, 0), (0, 1, 0), (-1, 2, 2), (2, -1, 1), (-3, -2, 3)]]
    count = 0
    for c, d in product(values, repeat=2):
        r, t = neg(inverse(conj(c))), neg(inverse(conj(d)))
        for b in [zero, t, *values]:
            a = times(neg(plus(one, times(b, conj(d)))), inverse(conj(c)))
            weight = neg(times(b, conj(d)))
            chord = plus(r, times(weight, neg(r))), times(weight, t)
            require(chord == (a, b), ("intercept", c, d, b, chord))
            hit = plus(times(a, conj(c)), times(b, conj(d)))
            require(hit == neg(one), ("incidence", c, d, a, b))
            count += 1
    print(f"PASS  {count} exact Gaussian polar chord samples, including both endpoints")


if __name__ == "__main__":
    check_terms()
    check_near()
    check_intercepts()
