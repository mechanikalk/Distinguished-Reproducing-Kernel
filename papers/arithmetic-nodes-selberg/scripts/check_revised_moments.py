"""Finite high-precision diagnostics for the revised theta/Jensen formulas.

These calculations are not interval certified and do not prove all-degree
hyperbolicity or RH/GRH. The matrices are computed from coefficients using
Newton identities, independently of the subsequent numerical polynomial roots.
"""
from pathlib import Path
import json
import math
import mpmath as mp

ROOT = Path(__file__).resolve().parents[1]
mp.mp.dps = 70
MAX_DEGREE = 8
THETA_CUTOFF = 10
INTERVALS = [0, mp.mpf('.5'), 1, mp.mpf('1.5'), 2, 3, 4, 5]


def phi(u):
    t = mp.exp(u)
    terms = [mp.exp(-mp.pi*t*n*n) for n in range(1, THETA_CUTOFF+1)]
    theta = 1 + 2*mp.fsum(terms)
    theta_prime = -2*mp.pi*mp.fsum((n*n)*terms[n-1] for n in range(1, THETA_CUTOFF+1))
    theta_second = 2*mp.pi**2*mp.fsum((n**4)*terms[n-1] for n in range(1, THETA_CUTOFF+1))
    big_prime = 2*theta*theta_prime
    big_second = 2*theta_prime**2 + 2*theta*theta_second
    return mp.sqrt(t)*(t*t*big_second+2*t*big_prime)/2


def integrate(f):
    return mp.quad(f, INTERVALS)


def xi(s):
    return s*(s-1)*mp.power(mp.pi,-s)*mp.gamma(s)*mp.zeta(s)*mp.dirichlet(s,[0,1,0,-1])


def newton_matrix(coeff_ascending):
    d = len(coeff_ascending)-1
    monic = [mp.mpf(1)] + [coeff_ascending[d-k]/coeff_ascending[d] for k in range(1,d+1)]
    powers = [mp.mpf(d)]
    for m in range(1,2*d-1):
        if m<=d:
            value = -mp.fsum(monic[k]*powers[m-k] for k in range(1,m))-m*monic[m]
        else:
            value = -mp.fsum(monic[k]*powers[m-k] for k in range(1,d+1))
        powers.append(value)
    return mp.matrix([[powers[i+j] for j in range(d)] for i in range(d)])


moments = [integrate(lambda u,n=n:phi(u)*u**(2*n)) for n in range(MAX_DEGREE+1)]
coefficients = [moments[n]/mp.factorial(2*n) for n in range(MAX_DEGREE+1)]
assert all(x>0 for x in coefficients)
kernel_checks=[]
for z in [mp.mpf(0),mp.mpf(1),mp.mpf(3),mp.mpc(2,'.25')]:
    actual=integrate(lambda u:phi(u)*mp.cos(z*u))
    expected=xi(mp.mpf('.5')+1j*z)
    error=abs(actual-expected)
    assert error<mp.mpf('1e-55')
    kernel_checks.append({'z':str(z),'absolute_error':mp.nstr(error,8)})

degree_checks=[]
for d in range(1,MAX_DEGREE+1):
    # Rescale x positively and divide by the positive constant coefficient.
    # This improves conditioning without changing real-rootedness or inertia.
    scale=coefficients[0]/(d*coefficients[1])
    coeff=[mp.factorial(d)/mp.factorial(d-k)*coefficients[k]*scale**k/coefficients[0] for k in range(d+1)]
    hermite=newton_matrix(coeff)
    assert all(hermite[j,j]>0 for j in range(d))
    normalized=mp.matrix([[hermite[i,j]/mp.sqrt(hermite[i,i]*hermite[j,j]) for j in range(d)] for i in range(d)])
    eigenvalues=mp.eigsy(normalized,eigvals_only=True)
    roots=mp.polyroots(list(reversed(coeff)),maxsteps=2000,extraprec=100)
    max_imag=max(abs(mp.im(r)) for r in roots)
    assert eigenvalues[0]>0
    assert max_imag<mp.mpf('1e-45')
    assert all(mp.re(r)<0 for r in roots)
    residual=max(abs(mp.polyval(list(reversed(coeff)),r)) for r in roots)
    degree_checks.append({'degree':d,'smallest_diagonally_normalized_Hermite_eigenvalue':mp.nstr(eigenvalues[0],20),'maximum_root_imaginary_part':mp.nstr(max_imag,8),'maximum_polynomial_residual':mp.nstr(residual,8),'scaled_roots':[mp.nstr(r,20) for r in roots]})

ratio=moments[0]*moments[2]/moments[1]**2
assert ratio<3
output={
 'status':'Numerical diagnostics passed; no certified quadrature or all-degree proof.',
 'working_decimal_digits':mp.mp.dps,
 'theta_positive_index_cutoff':THETA_CUTOFF,
 'u_integration_interval':[0,5],
 'certified_error_bounds':False,
 'coefficients_a_0_through_a_8':[mp.nstr(a,40) for a in coefficients],
 'positive_kernel_identity_checks':kernel_checks,
 'degree_two_moment_ratio_M0_M2_over_M1_squared':mp.nstr(ratio,30),
 'required_degree_two_upper_bound':3,
 'finite_Jensen_Hermite_checks':degree_checks,
 'all_diagnostic_assertions_passed':True}
(ROOT/'results/revised-moment-checks.json').write_text(json.dumps(output,indent=2)+'\n')
print(json.dumps(output,indent=2))
