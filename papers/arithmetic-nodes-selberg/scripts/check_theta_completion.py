"""High-precision diagnostic for the independently derived Gaussian theta identity.
The mathematical identity is proved in tex/main.tex; these checks are not a proof.
Uses mpmath from the bundled Python runtime.
"""
from pathlib import Path
import json
import mpmath as mp
mp.mp.dps = 45

def theta_minus_one(t):
    # For t>=1, |n|<=7 has error much smaller than the working precision.
    v = 1 + 2 * mp.fsum(mp.exp(-mp.pi*t*n*n) for n in range(1,8))
    return v*v - 1

def completed_direct(s):
    return s*(s-1)*mp.power(mp.pi,-s)*mp.gamma(s)*mp.zeta(s)*mp.dirichlet(s,[0,1,0,-1])

def completed_theta(s):
    # u<=5 omits a tail with exp(-pi*exp(u)) decay; for these s this is negligible.
    val = mp.quad(lambda u: theta_minus_one(mp.exp(u)) * (mp.exp(s*u)+mp.exp((1-s)*u)), [0,1,2,3,4,5])
    return (1+s*(s-1)*val)/4

rows=[]
for s in [mp.mpf(2), mp.mpc('.25',3), mp.mpc('.5',2)]:
    a,b=completed_direct(s),completed_theta(s)
    err=abs(a-b)
    symmetry=abs(b-completed_theta(1-s))
    assert err < mp.mpf('1e-35')
    assert symmetry < mp.mpf('1e-35')
    rows.append({'s':str(s), 'direct':mp.nstr(a,35), 'theta':mp.nstr(b,35),
                 'absolute_error':mp.nstr(err,8), 'symmetry_error':mp.nstr(symmetry,8)})
result={'precision_digits':mp.mp.dps, 'scope':'Numerical normalization checks only; no RH inference.', 'rows':rows,'all_assertions_passed':True}
path=Path(__file__).resolve().parents[1]/'results/theta-checks.json'
path.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
