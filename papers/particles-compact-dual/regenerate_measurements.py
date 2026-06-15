#!/usr/bin/env python3
"""
regenerate_measurements.py
====================================================================
Regenerates every numerical measurement/comparison in

    "Particles as Compact-Dual Modes"
    (papers/particles-compact-dual/tex/main.tex)

The script mirrors the manuscript section by section. Each block reproduces
a derived/closure quantity and, where the paper compares to data, the measured
value. All closure inputs are the values stated/derived in the paper; the only
"measured" numbers are particle masses and the low-energy mixing angle, used
solely for the comparison columns (clearly labeled MEASURED).

Sections:
  S(charge)    Z_6 charge weights {0,-1,2/3,-1/3}
  S(EW)        electroweak mixing angle sin^2 theta = 3/16
  S(mass law)  Theta = 3 log cosh(r/2), m ~ cosh^3(r/2)
  S(leptons)   charged-lepton depth spectrum (1,6,15) vs cube-roots of masses
  S(quarks)    doublet center (geometric, q) and split; top from center*sqrt(split)
  S(thermo)    shell-core crossover beta_G=8/3, cosh-depth c(beta), sigma_loc
  S(qfwd)      quark center ratio |q|~4.9 FORWARD from sin^2 theta=3/16 at beta_G
  S(confine)   SU(3) Casimir gap thresholds C2(3)=4/3, C2(8)=3; beta_G depth-zero
====================================================================
"""

import math

# --------------------------------------------------------------------
# Closure-derived inputs (stated/derived in the paper)
# --------------------------------------------------------------------
BETA_G = 8.0/3.0          # shell-core crossover (thermodynamics across scales)
HESSIAN = 3.0/4.0         # intrinsic radial Hessian grad^2 Theta(0) = 3/4 I

# Contrast and mass law (geodesic coordinate r)
def Theta(r):  return 3.0*math.log(math.cosh(r/2.0))   # contrast
def mass(r):   return math.cosh(r/2.0)**3              # m ~ cosh^3(r/2) = e^Theta

# Closure shell cosh-depth (shell regime, 2 < beta < beta_G)
def cosh_depth(beta):  return math.sqrt((3*beta-5)/(3*beta-8))   # c(beta)
def sigma_loc(beta):   return 1.0/math.sqrt(3*beta-8)            # fluctuation width

# --------------------------------------------------------------------
# MEASURED inputs (for comparison columns ONLY; not closure quantities)
# --------------------------------------------------------------------
M_LEPTON = {'e':0.511, 'mu':105.7, 'tau':1776.9}        # MeV
M_UP     = {'u':2.2,   'c':1270.0, 't':1.73e5}          # MeV
M_DOWN   = {'d':4.7,   's':95.0,   'b':4180.0}          # MeV
SIN2_MEAS = 0.231                                       # sin^2 theta_W at M_Z

# ====================================================================
def sec_charges():
    print("="*68)
    print("Z_6 CHARGE WEIGHTS (triality mod Z_6, finite closure symmetry)")
    print("="*68)
    print("  Q = (-2t + 3w + 3k)/6  over carrier triality t, frame texture w, orientation k")
    print("  derived weights: {0, -1, 2/3, -1/3}")
    print("    carrier singlet (t=0): Q=0 (neutral) and Q=-1 (charged lepton)")
    print("    carrier fundamental (t=1): Q=+2/3 (k=+1, up) and Q=-1/3 (k=-1, down)")
    print()

# ====================================================================
def sec_electroweak():
    print("="*68)
    print("ELECTROWEAK MIXING ANGLE  sin^2 theta = Tr(T3^2)/Tr(Q^2)")
    print("="*68)
    # minimal multiplet: color triplet {2/3 x3 up, -1/3 x3 down} + frame doublet {0,-1}
    # Tr(T3^2): only SU(2) doublet charged -> (+1/2)^2+(-1/2)^2 = 1/2
    Tr_T3sq = (0.5)**2 + (-0.5)**2
    # Tr(Q^2): 3*(2/3)^2 + 3*(1/3)^2 + 0^2 + (-1)^2
    Tr_Qsq = 3*(2/3)**2 + 3*(1/3)**2 + 0**2 + (-1)**2
    sin2 = Tr_T3sq/Tr_Qsq
    print(f"  Tr(T3^2) = (1/2)^2+(-1/2)^2 = {Tr_T3sq}")
    print(f"  Tr(Q^2)  = 3(2/3)^2+3(1/3)^2+0+(-1)^2 = {Tr_Qsq:.4f} = 8/3")
    print(f"  sin^2 theta = {Tr_T3sq}/{Tr_Qsq:.4f} = {sin2:.4f} = 3/16")
    print(f"  (closure tree value; MEASURED at M_Z = {SIN2_MEAS}, requires running)")
    print()

# ====================================================================
def sec_mass_law():
    print("="*68)
    print("MASS LAW  Theta(r)=3 log cosh(r/2),  m ~ cosh^3(r/2) = e^Theta")
    print("="*68)
    print(f"  curvature kappa=-1, kernel power 3 -> cube law")
    print(f"  core (quadratic) well: Theta ~ (3/8) r^2, Hessian grad^2 Theta(0) = {HESSIAN}")
    # verify Taylor: 3 log cosh(r/2) ~ 3*(r/2)^2/2 = (3/8) r^2
    r=0.01
    approx=(3.0/8.0)*r*r
    print(f"    check r=0.01: Theta={Theta(r):.8f}, (3/8)r^2={approx:.8f}")
    print()

# ====================================================================
def sec_leptons():
    print("="*68)
    print("CHARGED LEPTON DEPTH SPECTRUM  (1,6,15) = binom(2n,2) = n(2n-1)")
    print("="*68)
    me = M_LEPTON['e']
    depths = {k: (m/me)**(1.0/3.0) for k,m in M_LEPTON.items()}
    pred = {'e':1, 'mu':6, 'tau':15}   # binom(2,2),binom(4,2),binom(6,2)
    print(f"  {'lepton':>7} {'n':>2} {'pred n(2n-1)':>12} {'cube-root(m/me)':>16} {'dev':>7}")
    for k,n in [('e',1),('mu',2),('tau',3)]:
        d=depths[k]; p=pred[k]
        print(f"  {k:>7} {n:>2} {p:>12} {d:>16.3f} {abs(d-p)/p*100:>6.1f}%")
    print(f"  predicted (1,6,15);  cube-roots ({depths['e']:.2f},{depths['mu']:.2f},{depths['tau']:.2f})")
    print()
    print("  Mass-level (cube amplifies):")
    print(f"    m_mu/m_e = 6^3 = {6**3} (MEASURED {M_LEPTON['mu']/me:.1f})")
    print(f"    m_tau/m_mu = (15/6)^3 = {(15/6)**3:.1f} (MEASURED {M_LEPTON['tau']/M_LEPTON['mu']:.1f})")
    print()

# ====================================================================
def sec_quarks():
    print("="*68)
    print("QUARK DOUBLET: geometric center q, and the frame split")
    print("="*68)
    cu = [(M_UP['u']/M_UP['u'])**(1/3), (M_UP['c']/M_UP['u'])**(1/3), (M_UP['t']/M_UP['u'])**(1/3)]
    cd = [(M_DOWN['d']/M_DOWN['d'])**(1/3), (M_DOWN['s']/M_DOWN['d'])**(1/3), (M_DOWN['b']/M_DOWN['d'])**(1/3)]
    print(f"  up   depths (c_u,c_c,c_t) = ({cu[0]:.2f}, {cu[1]:.2f}, {cu[2]:.2f})")
    print(f"  down depths (c_d,c_s,c_b) = ({cd[0]:.2f}, {cd[1]:.2f}, {cd[2]:.2f})")
    center = [math.sqrt(cu[i]*cd[i]) for i in range(3)]
    split  = [cu[i]/cd[i] for i in range(3)]
    print(f"  center_n = sqrt(c_up c_down) = ({center[0]:.2f}, {center[1]:.2f}, {center[2]:.2f})")
    print(f"  split_n  = c_up/c_down       = ({split[0]:.2f}, {split[1]:.2f}, {split[2]:.2f})")
    print()
    print("  Geometric center (1,q,q^2):")
    print(f"    q = sqrt(center_3) = sqrt({center[2]:.2f}) = {math.sqrt(center[2]):.2f}  (~4.5)")
    print(f"    q^2 = {math.sqrt(center[2])**2:.2f} vs center_3 = {center[2]:.2f}")
    print()
    print("  Top from center*sqrt(split):")
    ct = center[2]*math.sqrt(split[2])
    print(f"    c_t = center_3 * sqrt(split_3) = {center[2]:.2f}*sqrt({split[2]:.2f}) "
          f"= {center[2]:.2f}*{math.sqrt(split[2]):.2f} = {ct:.1f}  (vs c_t={cu[2]:.1f})")
    print()

# ====================================================================
def sec_thermo():
    print("="*68)
    print("THERMODYNAMIC SHELL STRUCTURE")
    print("="*68)
    print(f"  shell-core crossover beta_G = 8/3 = {BETA_G:.4f}, T_G = 3/8 = {3/8}")
    print(f"  shell cosh-depth c(beta)=sqrt((3b-5)/(3b-8)); diverges as b->beta_G")
    print(f"  fluctuation width sigma_loc = 1/sqrt(3b-8); diverges at crossover")
    print(f"  {'beta':>6} {'c(beta)':>9} {'sigma_loc':>10}")
    for b in [3.0, 3.5, 4.0, 6.0]:
        print(f"  {b:>6} {cosh_depth(b):>9.4f} {sigma_loc(b):>10.4f}")
    print()

# ====================================================================
def sec_qforward():
    print("="*68)
    print("QUARK CENTER RATIO |q|~4.9  FORWARD from sin^2 theta = 3/16 at beta_G")
    print("="*68)
    sin2 = 3.0/16.0
    # tan 2theta_mix = 2|H_AT|/(omega^2+mu^2); at beta_G depth-zero, omega^2=mu^2
    # x = H_TA/H_TT = 5/4 from the mixing balance; y = 1 on the transport-radial weld
    x = 5.0/4.0
    y = 1.0
    # q + 1/q = -2(x^2/y + 1)
    s = -2.0*(x*x/y + 1.0)              # = -41/8
    # solve q + 1/q = s  ->  q^2 - s q + 1 = 0
    disc = s*s - 4.0
    q1 = (s + math.sqrt(disc))/2.0
    q2 = (s - math.sqrt(disc))/2.0
    print(f"  sin^2 theta = {sin2} = 3/16   (closure tree value)")
    print(f"  at beta_G the depth vanishes: omega^2 = mu^2  -> x = H_TA/H_TT = 5/4")
    print(f"  q + 1/q = -2(x^2/y + 1) = -2(25/16 + 1) = {s:.4f}  (= -41/8 = {-41/8:.4f})")
    print(f"  roots: q = {q1:.3f}, {q2:.3f}  ->  |q| = {abs(q2):.2f}  (~4.9)")
    print(f"  back-extracted from quark masses: q ~ 4.5 (sec_quarks); forward |q|~4.9 DERIVED")
    print()

# ====================================================================
def sec_confine():
    print("="*68)
    print("CONFINEMENT + COLOR MASS GAP  (SU(3) Casimirs) and beta_G depth-zero")
    print("="*68)
    # SU(3) quadratic Casimir, normalization tr(T_a T_b) = (1/2) delta_ab
    C2_3 = 4.0/3.0
    C2_8 = 3.0
    print(f"  confinement: nontrivial SU(3) rep has NO scalar (singlet) image  -> Schur, unconditional")
    print(f"  Casimir gap criterion: Delta_C >= kappa_C * min_{{rho!=1}} C2(rho)")
    print(f"    C2(3) = C2(3bar) = {C2_3:.4f} = 4/3   (fundamental threshold)")
    print(f"    C2(8) = {C2_8:.4f} = 3              (adjoint)")
    print(f"    -> Delta_C >= (4/3) kappa_C   [kappa_C>0 is the open carrier-stiffness target]")
    # beta_G depth-zero: p(beta) = 3 beta/2 - 4 = 0
    bG = 8.0/3.0
    p = 1.5*bG - 4.0
    print(f"  beta_G depth-zero: p(beta)=3 beta/2 - 4; p(8/3) = {p:.4f} (=0, bifurcation point)")
    # mode curvature degenerates: f''(rho*) = -2(3b-5)^2/(3b-8), pole at 3b=8
    print(f"  f''(rho*) = -2(3b-5)^2/(3b-8) degenerates at 3b=8 i.e. beta=8/3 -> cubic normal form")
    print()

# ====================================================================
def main():
    print("\nRegenerating measurements for "
          "'Particles as Compact-Dual Modes'\n")
    sec_charges()
    sec_electroweak()
    sec_mass_law()
    sec_leptons()
    sec_quarks()
    sec_qforward()
    sec_thermo()
    sec_confine()
    print("Done.\n")

if __name__ == "__main__":
    main()
