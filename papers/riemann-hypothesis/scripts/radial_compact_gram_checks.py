"""Checks of the literal radial Casimir continuation; no replacement DRK norm."""

import json
from contextlib import contextmanager
from fractions import Fraction


def jacobi_polynomial(degree):
    if not isinstance(degree, int) or degree < 0:
        raise ValueError("Degree must be a nonnegative integer")
    coefficients = [Fraction(1)]
    for j in range(degree):
        coefficients.append(coefficients[-1] * Fraction(
            (-degree+j)*(degree+2+j), (2+j)*(1+j)))
    return coefficients


def scalar_pairing(left, right):
    """Exact real polynomial pairing with compact radial weight y dy."""
    return sum((Fraction(a)*Fraction(b)/Fraction(i+j+2)
                for i, a in enumerate(left) for j, b in enumerate(right)), Fraction(0))


def threshold_pairing(polynomial):
    """Integral of y F_0(y) P(y), using F_0=-log(1-y)/y."""
    return sum((Fraction(coefficient)
                * sum((Fraction(1, k) for k in range(1, j+2)), Fraction(0)) / (j+1)
                for j, coefficient in enumerate(polynomial)), Fraction(0))


def normalized_gram_partial(tau, sigma, terms):
    tau, sigma = Fraction(tau), Fraction(sigma)
    if tau < 0 or sigma < 0 or not isinstance(terms, int) or terms < 1:
        raise ValueError("Nonnegative parameters and a positive term count required")
    partial = sum((2*Fraction(n)/((n*n+tau*tau)*(n*n+sigma*sigma))
                   for n in range(1, terms+1)), Fraction(0))
    return partial, Fraction(1, terms*terms)


def phase_lower_bound(r, tau):
    """Lower bound for -Re[N/(-tau/2+i)], valid uniformly over |N-1|<=r."""
    r, tau = Fraction(r), Fraction(tau)
    if not 0 <= r < 1 or tau < max(2, 4*r/(1-r)):
        raise ValueError("The proved tail threshold has not been reached")
    return (1-r)/(2*tau)


@contextmanager
def precision(bits=160):
    from flint import ctx
    previous = ctx.prec
    try:
        ctx.prec = bits
        yield
    finally:
        ctx.prec = previous


def as_arb(value):
    from flint import arb
    value = Fraction(value)
    return arb(value.numerator)/value.denominator


def amplitude(tau):
    from flint import arb
    if Fraction(tau) == 0:
        return arb(1)
    t = as_arb(tau)
    return (arb.pi()*t).sinh()/(arb.pi()*t)


def density(tau):
    from flint import arb
    if Fraction(tau) == 0:
        return arb(0)
    t = as_arb(tau)
    return 2*t**3/(arb.pi()*t).tanh()


def normalized_gram_closed(tau, sigma):
    from flint import acb, arb
    tau, sigma = Fraction(tau), Fraction(sigma)
    if tau == sigma:
        if tau == 0:
            return 2*arb(3).zeta()
        t = as_arb(tau)
        return -acb(1, t).polygamma(1).imag/t
    t, s = as_arb(tau), as_arb(sigma)
    # The common 2*psi(1) cancels in the divided difference.
    difference = 2*(acb(1, s).digamma().real-acb(1, t).digamma().real)
    return difference/(s*s-t*t)


def compact_wave(tau, y):
    from flint import acb
    t = as_arb(tau)
    return acb(as_arb(y)).hypgeom_2f1(acb(1, -t), acb(1, t), 2, abc=True)


def tail_coefficient_bound(endpoint):
    from flint import arb
    if endpoint < 11:
        raise ValueError("Use an endpoint at least 11 for the omega=1 bound")
    r = arb(endpoint)
    return (3*arb(2).sqrt()/(160*arb.pi()**as_arb(Fraction(3, 2)))
            * (arb.pi()*(r-1)).exp()/r**as_arb(Fraction(5, 2)))


def report():
    from compact_boundary_norm import source_boundary_values
    with precision():
        a, delta = source_boundary_values()
        if not abs(a) < as_arb(Fraction(7, 10)):
            raise ValueError("The arithmetic value does not certify the chosen tail bound")
        values = []
        for tau, sigma in [(0, 0), (0, 1), (1, 1), (Fraction(1, 2), 1)]:
            gram = amplitude(tau)*amplitude(sigma)*normalized_gram_closed(tau, sigma)
            values.append({"tau": str(tau), "sigma": str(sigma),
                           "scalar_compact_gram": gram.str(25)})
        return {
            "scope": "Literal Casimir-wave continuation, not an assigned closure-response norm",
            "scalar_compact_gram_values": values,
            "literal_continuation_preserves_full_radial_gram": False,
            "arithmetic_boundary_source_norm_squared": delta.str(25),
            "arithmetic_theta_at_zero": a.str(25),
            "tail_threshold": 10,
            "unit_interval_tail_coefficient_lower_bounds": {
                str(r): tail_coefficient_bound(r).str(20) for r in (11, 12, 15)
            },
            "ordinary_unchanged_coefficient_boundary_synthesis_converges": False,
            "abstract_drk_compact_gram_preservation_proved": False,
            "rh_proved": False,
        }


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
