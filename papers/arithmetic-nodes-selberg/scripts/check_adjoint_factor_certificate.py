#!/usr/bin/env python3
"""Exact theta-integral certificate for two 3x3 logarithmic Hankel blocks.

Only standard-library integers and fractions are used. Composite midpoint
Taylor integration has an interval sixth-derivative remainder on every cell.
Infinite theta and integration tails are explicitly included. See the paired
notes/adjoint-factor-certificate.md for the proof of every bound.
"""
from fractions import Fraction as Q
from math import comb, factorial, isqrt
from pathlib import Path
import json

S = 10**50
MESH_DENOMINATOR = 200
UPPER_ENDPOINT = 4
THETA_CUTOFF = 20
MAX_COEFFICIENT = 6


def ceildiv(a, b):
    return -((-a)//b)


class I:
    __slots__ = ('lo', 'hi')
    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        assert self.lo <= self.hi
    @classmethod
    def rat(cls, a, b=1):
        if isinstance(a, Q):
            a, b = a.numerator, a.denominator*b
        return cls(a*S//b, ceildiv(a*S, b))
    def __add__(self, other):
        if not isinstance(other, I): other = I.rat(other)
        return I(self.lo+other.lo, self.hi+other.hi)
    __radd__ = __add__
    def __neg__(self): return I(-self.hi, -self.lo)
    def __sub__(self, other): return self+-other
    def __rsub__(self, other): return -self+other
    def __mul__(self, other):
        if not isinstance(other, I): other = I.rat(other)
        corners = (self.lo*other.lo, self.lo*other.hi,
                   self.hi*other.lo, self.hi*other.hi)
        return I(min(corners)//S, ceildiv(max(corners), S))
    __rmul__ = __mul__
    def __truediv__(self, other):
        if not isinstance(other, I): other = I.rat(other)
        assert not other.lo <= 0 <= other.hi
        return self*I(S*S//other.hi, ceildiv(S*S, other.lo))
    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        value = I.rat(1)
        for _ in range(n): value = value*self
        return value
    def sqrt(self):
        assert self.lo >= 0
        lo = isqrt(self.lo*S)
        hi = isqrt(self.hi*S)
        hi += hi*hi < self.hi*S
        return I(lo, hi)


def polynomial(coefficients, x):
    value = coefficients[-1]
    if not isinstance(value, I): value = I.rat(value)
    for coefficient in coefficients[-2::-1]:
        value = value*x+coefficient
    return value


EXP29 = [I.rat(Q((-1)**k, factorial(k))) for k in range(30)]
EXP30 = EXP29+[I.rat(Q(1, factorial(30)))]


def expminus(x):
    assert x.lo >= 0
    # e^3>20 implies e^(-120)<20^(-40)<10^(-50).
    if x.lo >= 120*S:
        assert 20**40 > S
        return I(0, 1)
    assert x.hi <= 256*S
    v = x/512
    value = I(polynomial(EXP29, v).lo, polynomial(EXP30, v).hi)
    assert value.lo > 0
    for _ in range(9): value = value*value
    return value


def pi_interval():
    def atan(r):
        lower = sum(((-1)**k*r**(2*k+1)/Q(2*k+1)
                     for k in range(42)), Q(0))
        upper = lower+r**85/Q(85)
        return lower, upper
    l5, u5 = atan(Q(1,5))
    l239, u239 = atan(Q(1,239))
    lower, upper = 16*l5-4*u239, 16*u5-4*l239
    return I(lower.numerator*S//lower.denominator,
             ceildiv(upper.numerator*S, upper.denominator))


PI = pi_interval()
# Exact elementary constants used by the derivative and integration tails.
assert sum((Q(3**k,factorial(k)) for k in range(9)),Q(0)) > 20
assert sum((Q(1,factorial(k)) for k in range(5)),Q(0)) > Q(8,3)
assert Q(8,3)**4 > 50
assert PI.lo > 3*S
assert PI.hi**2 < 10*S*S
assert (1+Q(4,20)+Q(1,400))/(1-Q(1,20))**4 < 2
# If Phi(u)=e^(u/2)/2 sum r2(n)Q0(x)e^(-x), x=n*pi*e^u,
# then Phi^(j) uses Q_(j+1)=x Q_j'+(1/2-x)Q_j.
PHI_POLYS = []
p = [Q(0), Q(-2), Q(1)]
for j in range(7):
    PHI_POLYS.append([I.rat(c) for c in p])
    p = [(Q(k)+Q(1,2))*(p[k] if k < len(p) else 0)
         -(p[k-1] if k else 0) for k in range(len(p)+1)]

TAILS = []
p = [Q(0), Q(-2), Q(1)]
for j in range(7):
    coefficient_sum = sum(map(abs, p))
    # For n>=21, term ratios are at most (22/21)^9/20 < 1/10.
    tail = Q(40,9)*coefficient_sum*3**(j+2)*21**(j+3)/20**21
    radius = ceildiv(tail.numerator*S, tail.denominator)
    TAILS.append(I(-radius, radius))
    p = [(Q(k)+Q(1,2))*(p[k] if k < len(p) else 0)
         -(p[k-1] if k else 0) for k in range(len(p)+1)]
assert Q(22,21)**9/20 < Q(1,10)

R2 = {n: sum(a*a+b*b == n for a in range(-5,6) for b in range(-5,6))
      for n in range(1, THETA_CUTOFF+1)}
R2 = {n: count for n, count in R2.items() if count}


def phi_derivatives(u, order):
    y = PI/expminus(u)
    prefactor = I.rat(1,2)/expminus(u/2)
    values = [I.rat(0) for _ in range(order+1)]
    for n, count in R2.items():
        x = n*y
        decay = expminus(x)
        for j in range(order+1):
            values[j] = values[j]+count*polynomial(PHI_POLYS[j], x)*decay
    return [prefactor*(values[j]+TAILS[j]) for j in range(order+1)]


def weighted_derivative(n, j, u_powers_over_factorials, phi):
    return sum((comb(j,k)*phi[j-k]*u_powers_over_factorials[2*n-k]
                for k in range(min(j,2*n)+1)), I.rat(0))


def powers_over_factorials(u):
    values = [I.rat(1)]
    for k in range(1, 2*MAX_COEFFICIENT+1):
        values.append(values[-1]*u/k)
    return values


def integrate_coefficients():
    denominator = MESH_DENOMINATOR
    total = [I.rat(0) for _ in range(MAX_COEFFICIENT+1)]
    h = Q(1, denominator)
    for j in range(UPPER_ENDPOINT*denominator):
        cell = I(j*S//denominator, ceildiv((j+1)*S, denominator))
        middle = I.rat(2*j+1, 2*denominator)
        at_middle = phi_derivatives(middle, 4)
        on_cell = phi_derivatives(cell, 6)
        powers_middle = powers_over_factorials(middle)
        powers_cell = powers_over_factorials(cell)
        for n in range(MAX_COEFFICIENT+1):
            f0 = weighted_derivative(n,0,powers_middle,at_middle)
            f2 = weighted_derivative(n,2,powers_middle,at_middle)
            f4 = weighted_derivative(n,4,powers_middle,at_middle)
            f6 = weighted_derivative(n,6,powers_cell,on_cell)
            radius = max(abs(f6.lo),abs(f6.hi))
            rem = ceildiv(radius, 322560*denominator**7)
            total[n] = total[n]+f0*h+f2*(h**3/24)+f4*(h**5/1920)+I(-rem,rem)
    # u^(2n)/(2n)! <= e^u; Phi(u)<=40e^(5u/2)e^(-3e^u).
    # e^4>50, and e^(-150)<20^(-50). This bound applies to every a_n.
    integration_tail = 40*Q(1,20**50)*(Q(50**3,3)+Q(50**2,3)+Q(100,9)+Q(2,27))
    tail_integer = ceildiv(integration_tail.numerator*S, integration_tail.denominator)
    return [value+I(0,tail_integer) for value in total], integration_tail


def logarithmic_moments(coefficients):
    logarithmic = []
    for n in range(2*3):
        numerator = (n+1)*coefficients[n+1]
        for k in range(1,n+1): numerator = numerator-coefficients[k]*logarithmic[n-k]
        logarithmic.append(numerator/coefficients[0])
    return [((-1)**n)*value for n,value in enumerate(logarithmic)]


def ldl(matrix):
    d = len(matrix)
    lower = [[I.rat(int(i==j)) for j in range(d)] for i in range(d)]
    pivots = []
    for j in range(d):
        pivot = matrix[j][j]
        for k in range(j): pivot = pivot-lower[j][k]**2*pivots[k]
        assert pivot.lo > 0, ('uncertified pivot',j,pivot.lo,pivot.hi)
        pivots.append(pivot)
        for i in range(j+1,d):
            value = matrix[i][j]
            for k in range(j): value = value-lower[i][k]*lower[j][k]*pivots[k]
            lower[i][j] = value/pivot
    # R=diag(sqrt(pivots))*L^T, so H=R^T R.
    upper = [[pivots[i].sqrt()*lower[j][i] if j>=i else I.rat(0)
              for j in range(d)] for i in range(d)]
    return lower,pivots,upper


def interval_json(value):
    return {'lower_numerator':str(value.lo),'upper_numerator':str(value.hi),
            'common_denominator':str(S)}


def fraction_json(value):
    return {'numerator':str(value.numerator),'denominator':str(value.denominator)}


def main():
    coefficients, tail = integrate_coefficients()
    assert all(value.lo>0 for value in coefficients)
    c = logarithmic_moments(coefficients)
    assert all(value.lo>0 for value in c)
    blocks=[]
    thresholds=[[Q(1,10),Q(13,100),Q(3,100)],
                [Q(9,100),Q(7,100),Q(1,125)]]
    readable_bounds=[[(839801,839802),(3945152,3945153),(5848630,5848631)],
                     [(2638266,2638267),(19960357,19960359),(9459550,9459552)]]
    for shift in (0,1):
        matrix=[[c[i+j+shift]*100**(i+j+shift) for j in range(3)] for i in range(3)]
        lower,pivots,upper=ldl(matrix)
        for value,threshold in zip(pivots,thresholds[shift]):
            assert Q(value.lo,S)>threshold
        determinant=pivots[0]*pivots[1]*pivots[2]
        roots=[value.sqrt() for value in pivots]
        unit_upper=[[I.rat(1) if i==j else upper[i][j]/roots[j] if i<j else I.rat(0)
                     for j in range(3)] for i in range(3)]
        pivot_normalized=[[matrix[i][j]/(roots[i]*roots[j]) for j in range(3)] for i in range(3)]
        for (i,j),(lo,hi) in zip(((0,1),(0,2),(1,2)),readable_bounds[shift]):
            assert Q(unit_upper[i][j].lo,S) >= Q(lo,10**6)
            assert Q(unit_upper[i][j].hi,S) <= Q(hi,10**6)
        blocks.append({
            'shift':shift,'dimension':3,
            'scaling':'scaled_H = 100^shift * diag(1,100,10000) * B3 * diag(1,100,10000)',
            'entries':[[interval_json(v) for v in row] for row in matrix],
            'unit_lower_L':[[interval_json(v) for v in row] for row in lower],
            'positive_LDL_pivots':[interval_json(v) for v in pivots],
            'strict_rational_pivot_lower_bounds':[fraction_json(v) for v in thresholds[shift]],
            'upper_adjoint_factor_R':[[interval_json(v) for v in row] for row in upper],
            'pivot_normalized_unit_upper_S':[[interval_json(v) for v in row] for row in unit_upper],
            'readable_S01_S02_S12_enclosures':[{'lower':fraction_json(Q(lo,10**6)),
                                               'upper':fraction_json(Q(hi,10**6))}
                                              for lo,hi in readable_bounds[shift]],
            'pivot_normalized_Gram_A':[[interval_json(v) for v in row] for row in pivot_normalized],
            'determinant_interval':interval_json(determinant),
            'exact_factor_definition':'R=diag(sqrt(delta_0),sqrt(delta_1),sqrt(delta_2))*L^T; scaled_H=R^T R',
            'preferred_determinant_one_factor':'S=R*diag(delta)^(-1/2) is unit upper triangular; A=diag(delta)^(-1/2)*scaled_H*diag(delta)^(-1/2)=S^T*S; det(S)=det(A)=1, and all leading principal factors agree with the lower-dimensional constructions',
            'alternative_scalar_determinant_one_factor':'T=(delta_0*delta_1*delta_2)^(-1/6)*R; det(T)=1 and T^T*T=scaled_H/det(scaled_H)^(1/3)',
        })
    result={
        'status':'proved by exact rational integral enclosures and interval LDL',
        'claim':'B3^(0) and B3^(1) are positive definite; their exact adjoint factors and determinant-one normalizations exist',
        'scope':'Only these two finite 3x3 blocks and their leading principal subblocks; no all-size/RH conclusion.',
        'parameters':{'integer_scale':str(S),'mesh_denominator':MESH_DENOMINATOR,
                      'integration_interval':[0,UPPER_ENDPOINT],'theta_cutoff':THETA_CUTOFF,
                      'midpoint_taylor_even_orders':[0,2,4],'remainder_derivative_order':6,
                      'exp_taylor_degrees':[29,30],'exp_argument_divisor':512,'exp_squarings':9},
        'pi_interval':interval_json(PI),'coefficient_integration_tail_bound':fraction_json(tail),
        'coefficients_a0_through_a6':[interval_json(v) for v in coefficients],
        'logarithmic_moments_c0_through_c5':[interval_json(v) for v in c],
        'certified_blocks':blocks,
    }
    output=Path(__file__).resolve().parents[1]/'results'/'adjoint-factor-certificate.json'
    output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':main()
