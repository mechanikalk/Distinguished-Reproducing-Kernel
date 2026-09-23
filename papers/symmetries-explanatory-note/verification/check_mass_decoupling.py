"""Check the proposed decoupling family and its native transport limitation."""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / ".build" / "python-deps"))
import sympy as sp

checks = []


def zero(name, expression):
    values = list(expression) if isinstance(expression, sp.MatrixBase) else [expression]
    assert all(sp.simplify(value) == 0 for value in values), name
    checks.append(name)


u, mu = sp.symbols("u mu", positive=True)
a, g, E = sp.symbols("a g E", real=True)
G = sp.diag(1,u**2)
B = sp.diag(1,u)
T = sp.Matrix([[a,u**2*g],[g,mu]])
zero("native-metric self-adjointness", T.T*G-G*T)
H = sp.simplify(B*T*B.inv())
zero("normalized mixing has square-root suppression", H-sp.Matrix([[a,u*g],[u*g,mu]]))
zero("massive block survives boundary limit", H.subs(u,0)-sp.diag(a,mu))
sigma = u**2*g**2/(E-mu)
zero("exact Schur determinant", (E*sp.eye(2)-H).det()-(E-mu)*(E-a-sigma))
zero("mediated response vanishes", sp.limit(sigma,u,0))
H0 = H.subs(a,0)
lower = (mu-sp.sqrt(mu**2+4*g**2*u**2))/2
upper = (mu+sp.sqrt(mu**2+4*g**2*u**2))/2
for label, value in (("lower",lower),("upper",upper)):
    zero(f"{label} eigenvalue", (value*sp.eye(2)-H0).det())
zero("light eigenvalue vanishes", sp.limit(lower,u,0))
zero("massive eigenvalue remains", sp.limit(upper,u,0)-mu)
zero("leading light shift", sp.limit(lower/u**2,u,0)+g**2/mu)

r = sp.symbols("r", positive=True)
phi, theta = sp.symbols("phi theta", real=True)
delta = 1-r**2
J = sp.diag(1,1,-1)
# Since 0<r<1, sqrt(delta) is real. Set daggers explicitly to avoid
# asking symbolic conjugation to infer an interval assumption.
eP = sp.Matrix([0,1,0])
eQ = sp.Matrix([sp.exp(sp.I*phi),0,r])/sp.sqrt(delta)
frame = eP.row_join(eQ)
dagger = sp.Matrix([[0,1,0],[sp.exp(-sp.I*phi)/sp.sqrt(delta),0,r/sp.sqrt(delta)]])
Z = sp.Matrix([r*sp.exp(sp.I*phi),0,1])
zero("orthonormal complement frame", dagger*J*frame-sp.eye(2))
zero("frame is orthogonal to projective line", dagger*J*Z)
zero("radial connection preserves sectors", dagger*J*frame.diff(r))
zero("Hopf connection confines phase to Q", dagger*J*frame.diff(phi)-sp.diag(0,sp.I/delta))

n = sp.Matrix([sp.cos(theta),sp.sin(theta)])
v = sp.Matrix([-sp.sin(theta),sp.cos(theta)])
horizontalP = sp.Matrix([v[0],v[1],0])
horizontalQ = sp.Matrix([n[0],n[1],r])/sp.sqrt(delta)
omegaPQ = (horizontalP.T*J*horizontalQ.diff(theta))[0]
zero("horizontal angular mixing", omegaPQ-1/sp.sqrt(delta))
zh = r*n
metric = (delta*sp.eye(2)+zh*zh.T)/delta**2
gtheta = (4*zh.diff(theta).T*metric*zh.diff(theta))[0]
zero("angular metric speed", gtheta-4*r**2/delta)
unit_mixing = sp.simplify(omegaPQ*sp.sqrt(delta)/(2*r))
zero("unit-speed angular mixing persists", sp.limit(unit_mixing,r,1,dir="-")-sp.Rational(1,2))

result = {
    "status":"passed", "check_count":len(checks), "checks":checks,
    "candidate":"regular metric-self-adjoint response with preserved P/Q sectors",
    "cross_coupling":"sqrt(delta) C",
    "mediated_response":"delta C^dagger (E-D)^(-1) C",
    "massive_block_limit":"D, unchanged",
    "native_radial_and_Hopf_mixing":0,
    "native_horizontal_unit_speed_mixing_limit":"1/2",
    "scope":"Candidate decoupling family verified. Generic native transport does not decouple; no physical mass-sector identification or gravitational decoupling is established."
}
(ROOT/"verification"/"mass-decoupling-results.json").write_text(json.dumps(result,indent=2)+"\n")
print(f"PASS: {len(checks)} exact decoupling and transport checks")
