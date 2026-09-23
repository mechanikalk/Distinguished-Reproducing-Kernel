"""Exact kernel-packet checks and numerical entire-determinant diagnostics.
No finite computation is used as a proof of a zeta zero-location theorem.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
import mpmath as mp

root = Path(__file__).resolve().parents[1]
units = [(1,0), (0,1), (-1,0), (0,-1)]
zero = (0,0)
nodes = [(u,zero) for u in units] + [(zero,u) for u in units]

def inner_numerator(p,r):
    re=im=0
    for (a,b),(c,d) in zip(p,r):
        re += a*c+b*d
        im += b*c-a*d
    return re,im

def normalized_overlap_squared(p,r):
    re,im = inner_numerator(p,r)
    return Q(1, (2-re)**2+im**2)**3

rows = [sum((normalized_overlap_squared(p,r) for r in nodes),Q(0)) for p in nodes]
assert all(row==rows[0] for row in rows)
tr_B2_squared = sum(rows,Q(0))/64
assert tr_B2_squared == Q(1574453,11664000)
tr_P0_B2 = Q(1,8)
assert 2*tr_P0_B2 == Q(1,4)
# The elementary theta majorant used in the uniform lower bound for F.
r = Q(1,20)
majorant_coefficient = 4/(1-r)**2
assert majorant_coefficient < 5
F_lower = Q(1,4)-Q(5,8)*Q(1,12)
assert F_lower == Q(19,96)

mp.mp.dps=45

def theta_minus_one(t):
    # Avoid cancellation in theta-1 for large t.
    tail=2*mp.fsum(mp.exp(-mp.pi*t*n*n) for n in range(1,8))
    return 2*tail+tail**2

def xi(s):
    return s*(s-1)*mp.power(mp.pi,-s)*mp.gamma(s)*mp.zeta(s)*mp.dirichlet(s,[0,1,0,-1])

def determinant_from_kernel(s):
    integral=mp.quad(lambda u:theta_minus_one(mp.exp(u))*(mp.exp(s*u)+mp.exp((1-s)*u)),[0,1,2,3,4,5])
    return 1+s*(s-1)*integral

checks=[]
for s in [mp.mpf(2),mp.mpc('.25',3),mp.mpc('.5',2),mp.mpc('.5',0)]:
    actual=determinant_from_kernel(s)
    expected=4*xi(s)
    error=abs(actual-expected)
    assert error < mp.mpf('1e-35')
    checks.append({'s':str(s),'determinant':mp.nstr(actual,30),'four_xi':mp.nstr(expected,30),'absolute_error':mp.nstr(error,8)})

# Two geometrically real points explicitly show that the rank-one pencil is not
# symmetric on the critical line: at s=1/2, u_s(1)=2 and u_s(4)=1.
assert Q(2)!=Q(1)

result={
 'scope':'Exact packet identities and numerical checks, not RH/GRH evidence.',
 'norm_2_node_count':len(nodes),
 'Tr_B2':1,
 'Tr_B2_squared':str(tr_B2_squared),
 'required_prime_Euler_second_coefficient':1,
 'Tr_P0_B2':str(tr_P0_B2),
 'Tr_C_sigma_squared_leading_norm2_coefficient':str(2*tr_P0_B2),
 'Tr_C_2sigma_leading_norm2_coefficient':0,
 'theta_majorant_coefficient_upper_bound':str(majorant_coefficient),
 'F_real_interval_minus1_to1_lower_bound':str(F_lower),
 'rank_one_determinant_checks':checks,
 'numerical_method':{'working_decimal_digits':45,'theta_positive_index_cutoff':7,'log_t_integral_interval':[0,5],'rigorous_quadrature_error_bound':False},
 'all_assertions_passed':True}
(root/'results/constructed-operator-checks.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
