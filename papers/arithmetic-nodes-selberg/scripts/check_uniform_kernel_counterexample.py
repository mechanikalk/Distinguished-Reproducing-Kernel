#!/usr/bin/env python3
"""Exact finite witness: square-root log-concavity does not imply Hankel positivity.

The density is exp(-u*u-delta*(cosh(u)-1))*(1+u*u/5+u**4/50),
delta = 10**(-14).  No transcendental evaluation is needed.  The proof of
the moment enclosures is in notes/uniform-kernel-investigation.md.
"""

from fractions import Fraction as F
from math import factorial
import json


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = F(lo if hi is None else hi)
        assert self.lo <= self.hi

    @staticmethod
    def coerce(value):
        return value if isinstance(value, Interval) else Interval(value)

    def __add__(self, other):
        other = self.coerce(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __mul__(self, other):
        other = self.coerce(other)
        values = [self.lo * other.lo, self.lo * other.hi,
                  self.hi * other.lo, self.hi * other.hi]
        return Interval(min(values), max(values))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.coerce(other)
        assert other.lo > 0
        return self * Interval(1 / other.hi, 1 / other.lo)

    def outward_decimal(self, digits=18):
        scale = 10 ** digits
        lo = self.lo * scale
        hi = self.hi * scale
        return {"lower_numerator": lo.numerator // lo.denominator,
                "upper_numerator": -((-hi.numerator) // hi.denominator),
                "denominator": scale}


def main():
    delta = F(1, 10 ** 14)
    coefficients = []
    for n in range(5):
        gaussian = F(1, 4 ** n * factorial(n)) * (
            1 + F(2 * n + 1, 10)
            + F((2 * n + 1) * (2 * n + 3), 200))
        error_per_delta = F(3, 2 ** (n + 1) * factorial(n)) * (
            1 + F(2 * n + 1, 5)
            + F((2 * n + 1) * (2 * n + 3), 50))
        coefficient = Interval(gaussian - delta * error_per_delta, gaussian)
        assert coefficient.lo > 0
        coefficients.append(coefficient)

    logarithmic_coefficients = []
    for n in range(4):
        numerator = (n + 1) * coefficients[n + 1]
        for k in range(1, n + 1):
            numerator -= coefficients[k] * logarithmic_coefficients[n - k]
        logarithmic_coefficients.append(numerator / coefficients[0])
    c = [(-1) ** n * value
         for n, value in enumerate(logarithmic_coefficients)]
    determinant = c[1] * c[3] - c[2] * c[2]

    assert c[3].hi < F(-117, 10 ** 8)
    assert determinant.lo > F(-137, 10 ** 11)
    assert determinant.hi < F(-136, 10 ** 11)

    print(json.dumps({
        "density": "exp(-u^2-delta*(cosh(u)-1))*(1+u^2/5+u^4/50)",
        "delta": str(delta),
        "arithmetic": "Exact integer and Fraction interval arithmetic",
        "moment_bound": "a_n in [g_n-delta*h_n,g_n]; see investigation note",
        "c_intervals": [value.outward_decimal() for value in c],
        "shifted_2_by_2_determinant": determinant.outward_decimal(),
        "assertions": {
            "c3_below_minus_117_over_10_to_8": True,
            "determinant_between_minus_137_and_minus_136_over_10_to_11": True,
        },
    }, indent=2))


if __name__ == "__main__":
    main()
