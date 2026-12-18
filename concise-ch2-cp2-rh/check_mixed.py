"""Separate the zeros of zeta from those of two finite determinants.

Run with python3 -B check_mixed.py. POSITIVITY.md gives the fixed point
arguments, the analytic remainder bounds and the two disk exclusions.
"""
from fractions import Fraction as F
from math import factorial


def check(ok):
    if not ok:
        raise ArithmeticError("failed to certify the stated enclosure")


class Ball:
    """A complex center with rational coordinates and an absolute error bound."""

    def __init__(self, x, y=0, radius=0):
        self.x, self.y, self.r = F(x), F(y), F(radius)
        check(self.r >= 0)

    def size(self):
        return abs(self.x) + abs(self.y)

    def __add__(self, b):
        return Ball(self.x+b.x, self.y+b.y, self.r+b.r)

    def __neg__(self):
        return Ball(-self.x, -self.y, self.r)

    def __mul__(self, b):
        error = self.r*b.size() + self.size()*b.r + self.r*b.r
        return Ball(self.x*b.x-self.y*b.y, self.x*b.y+self.y*b.x, error)

    def rounded(self):
        scale = 10**26
        x, y = F(self.x*scale // 1, scale), F(self.y*scale // 1, scale)
        radius = self.r + abs(x-self.x) + abs(y-self.y)
        return Ball(x, y, F(-(-radius*scale // 1), scale))


def log_ball(n):
    # log n = 2 atanh((n-1)/(n+1)). Bound the tail geometrically.
    x = F(n-1, n+1)
    check(0 < x < 1)
    terms = 100
    s = sum(2*x**k/k for k in range(1, 2*terms, 2))
    tail = 2*x**(2*terms+1)/((2*terms+1)*(1-x*x))
    return Ball(s, 0, tail).rounded()


def exponential(z, bound=120, degree=512):
    # On the segment from the center to any possible input, Re < 2,
    # hence |exp| < 9. Evaluate the center polynomial exactly with a
    # common integer denominator to avoid roundoff from cancellation.
    check(z.x+z.r < 2 and z.size() <= bound < degree)
    d = z.x.denominator*z.y.denominator
    a, b = int(d*z.x), int(d*z.y)
    x, y, den = 1, 0, 1
    for k in range(degree, 0, -1):
        den *= k*d
        x, y = den + a*x - b*y, b*x + a*y
    tail = F(bound**(degree+1), factorial(degree+1))/(1-F(bound,degree+2))
    return Ball(F(x,den), F(y,den), 9*z.r+tail).rounded()


def factor(n, s):
    log = log_ball(n)
    p = exponential(log*s)
    q = exponential(log*(Ball(1)+(-s)))
    return p+q, log*(p+(-q))


def zeta_exclusion(s, r):
    # Enclose the first 31 terms and half of term 32 throughout the disk.
    # Evaluate exp(z/16) by a short Taylor sum and then square four times.
    disk = Ball(s.x, s.y, r)
    total = Ball(1)
    for n in range(2,33):
        z = (-disk)*log_ball(n)*Ball(F(1,16))
        term = exponential(z, bound=20, degree=128)
        for _ in range(4):
            term = (term*term).rounded()
        total = total + (term if n < 32 else term*Ball(F(1,2)))
    check(total.x-total.r > F(5,4))
    # The trapezoidal remainder for f(x)=x^(-s) is bounded by
    # the integral of |f''|/8 from 32 to infinity. See POSITIVITY.md.
    check(s.x-r > F(4,5) and s.y-r > 70)
    check((abs(s.x)+1+r)**2+(abs(s.y)+r)**2 < 72**2)
    error = F(72**2,8*512)/F(9,5)
    check(F(5,4)-F(2,70)-error > F(1,2))


def inverse(z):
    norm = z.x**2 + z.y**2
    low = max(abs(z.x),abs(z.y))
    check(low > z.r)
    return Ball(z.x/norm, -z.y/norm, z.r/(low*(low-z.r)))


def zeta_approximation(center, r):
    # Two endpoint corrections for the tail starting at N. Evaluate
    # both the approximation and its derivative throughout the disk.
    n = 32
    s = Ball(center.x, center.y, r)
    check(s.x-r > 0)
    value, derivative = Ball(1), Ball(0)
    for k in range(2,n+1):
        log = log_ball(k)
        p = exponential((-center)*log*Ball(F(1,4)), bound=20, degree=128)
        for _ in range(2):
            p = (p*p).rounded()
        # |d/ds k^(-s)| <= log k in Re s > 0.
        term = Ball(p.x, p.y, p.r+r*(log.size()+log.r))
        if k < n:
            value = value + term
            derivative = derivative + (-log)*term
    v = inverse(s+Ball(-1))
    u, w = s+Ball(1), s+Ball(2)
    b, c = Ball(F(1,12*n)), Ball(F(-1,720*n**3))
    g = Ball(F(1,2)) + Ball(n)*v + b*s + c*s*u*w
    dg = Ball(-n)*v*v + b + c*(u*w+s*w+s*u)
    return value + term*g, derivative + term*(dg+(-log)*g)


def zeta_zero():
    center = Ball("0.5", "14.13472514173469")
    r = F(1,1000)
    disk = Ball(center.x, center.y, r)
    check(center.x-r > F(2,5) and center.x+r < 1 and center.y-r > 14)
    check((center.x+3+r)**2+(center.y+r)**2 < 15**2)
    log = log_ball(32)
    check(log.size()+log.r < 4)
    # The fourth-order integral remainder and its derivative, uniformly.
    e = F(15**4,720*2**17)/F(17,5)
    de = e*(F(4,14)+4+F(5,17))
    value, _ = zeta_approximation(center, 0)
    _, derivative = zeta_approximation(center, r)
    check(value.size()+value.r+e < r/3)
    diff = derivative+Ball(-1)
    check(diff.size()+diff.r+de < F(2,3))
    # Both determinants stay nonzero on the entire disk.
    a, _ = factor(2, disk)
    b, _ = factor(5, disk)
    mixed = a*b + Ball(-7)
    check(mixed.x-mixed.r > 1)
    u = Ball(2)*disk + Ball(-1)
    shared = (u*u+Ball(3))*(u*u+Ball(6))+Ball(-7)
    check(shared.x-shared.r > 600000)
    print("A zeta zero lies within 1e-3 of 0.5 + 14.13472514173469 i.")
    print("Re of the shared determinant exceeds 600000 and Re of the mixed determinant exceeds 1 there.")


def certify():
    center = Ball("0.987116258757153", "70.81646559872468")
    r = F(1,10**8)
    check(F(1,2) < center.x-r and center.x+r < 1 and center.y > r)
    a, da = factor(2, center)
    b, db = factor(5, center)
    f = a*b + Ball(-7)
    df = da*b + a*db + Ball(-18)
    # Use the l1 bound also for the complex derivative error.
    residual = f.size()+f.r
    lower = max(abs(f.x),abs(f.y))-f.r
    check(0 < lower <= residual < F(1,10**11))
    check(f.r < F(2,10**22))
    check(df.size()+df.r < 2)
    # On the closed disk |A_n^(k)| <= 2n (log n)^k, k = 0,1,2.
    # The bounds log 2 < 1 and log 5 < 2 give |F''| <= 40 * 3^2.
    check(log_ball(2).size()+log_ball(2).r < 1)
    check(log_ball(5).size()+log_ball(5).r < 2)
    check(a.y+a.r+4*r < 0 and b.y-b.r-20*r > 0)
    contraction = (2+360*r)/18
    check(contraction < F(1,8) and F(1,10**11)/18 + contraction*r < r)
    # Separate the chosen disk radius, the value enclosure at the
    # center, and the distance from the center to the exact root.
    check(lower/(18*(1+contraction)) > F(5,10**15))
    check(residual/(18*(1-contraction)) < F(8,10**15))
    zeta_exclusion(center, r)
    print("Mixed determinant certified within 1e-8 of 0.987116258757153 + 70.81646559872468 i.")
    print("Distance to that center is strictly between 5e-15 and 8e-15.")
    print("The two shifts have opposite, nonzero imaginary parts throughout the disk.")
    print("Re zeta(s) > 1/2 throughout this disk.")


if __name__ == "__main__":
    certify()
    zeta_zero()
