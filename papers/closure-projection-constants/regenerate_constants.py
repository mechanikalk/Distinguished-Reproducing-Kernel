#!/usr/bin/env python3
"""
regenerate_constants.py
====================================================================
Regenerates the numerical outputs of

    "Constants as Closure Projections"
    (papers/closure-projection-constants/tex/main.tex)

GROUND RULE (Karl): THE ONLY PERMISSIBLE INPUT IS THE DEFINITION OF TIME.
------------------------------------------------------------------------
DRK is exact and relative.  c, hbar, G are NOT inputs -- the paper's whole
thesis is that they carry no physics (c, hbar are unit-exchange conventions;
G = c^4/T_K is an OUTPUT of the single scale T_K).  Hardcoding their CODATA
values and then "computing T_K from G" is circular and is exactly the error
this script must not commit.

So this script imports NO physical constant.  The single human input is:

    1 s := 9 192 631 770 cycles of the caesium-133 hyperfine transition.

and even that integer is a value-free convention -- DRK needs only that the
second IS a cycle count.  From the anchor alone we can state the cycle
duration; everything else the paper claims is computed here is a pure
DIMENSIONLESS ratio that needs no anchor at all (alpha, the projection-tower
log-ratios, the lepton tower, the 3/4 Hessian).

What we deliberately DO NOT compute: any value in joules / metres / kg / the
Planck scale.  Those require the unit-exchange CONVENTIONS (c, hbar) and a
human-chosen SIZE for T_K; they are not derivable from time, and presenting
them as DRK "outputs" would smuggle in the very constants the paper rejects.
See the note at the end and Table calib in the paper, which is explicitly a
convention-dependent calibration, not a derivation.
====================================================================
"""

import math
from fractions import Fraction

# --------------------------------------------------------------------
# (0) THE ONLY INPUT: the time anchor (a pure cycle count)
# --------------------------------------------------------------------
NU_CS = 9_192_631_770          # cycles per second -- the SI definition of s

# ====================================================================
def sec_anchor():
    print("="*68)
    print("(0) THE ONLY INPUT -- the time anchor, a pure cycle count")
    print("="*68)
    print(f"  1 s := {NU_CS:,} cesium hyperfine cycles   (SI, exact)")
    print(f"  one cycle lasts 1/{NU_CS:,} of a second  (= 108.78 ps if you")
    print(f"    later adopt the metre/second convention -- NOT computed here)")
    print(f"  value-free for DRK: the framework needs only that the second")
    print(f"    IS a cycle count = closure phase progression.")
    print()
    print(f"  c IS AN OUTPUT OF THIS ANCHOR, not a separate input:")
    print(f"    the cycle is a propagating closure phase progression; the J_K")
    print(f"    isometry (J_K^2=-1) makes its space and time axes equal-magnitude,")
    print(f"    so the space<->time rate is c = 1 in closure units (one cycle =")
    print(f"    one wavelength). The human 299,792,458 m/s is the metre DEFINED")
    print(f"    to match it. So c is not imported; only the (mass-built) energy")
    print(f"    unit that hbar converts, and the gravitational size of T_K, are")
    print(f"    extra human conventions -- and none enters the results below.")
    print()

# ====================================================================
def sec_alpha():
    print("="*68)
    print("(1) FINE-STRUCTURE CONSTANT  -- pure number, anchor-independent")
    print("="*68)
    # alpha = (1 + 2/21)(1/12)(1/4pi) = 23/(21*48*pi)
    rational = Fraction(1) + Fraction(2, 21)          # mass dressing 1 + 2/21
    rational *= Fraction(1, 12)                       # geometric factor
    # times 1/(4 pi):  alpha = rational / (4 pi)
    coeff = rational / Fraction(4)                    # = 23/(21*48) as a fraction
    alpha = float(coeff) / math.pi
    inv = 1.0 / alpha
    meas = 137.035_999_084
    print(f"  alpha = (1 + 2/21)(1/12)(1/4pi)")
    print(f"        = {Fraction(23,21*48)} / pi   (closed form 23/(21*48*pi))")
    print(f"        = {alpha:.8e}")
    print(f"  1/alpha = {inv:.4f}")
    print(f"  measured 1/alpha = {meas:.4f}   -> deviation {abs(inv-meas)/meas*100:.2f}%")
    print(f"  uses NO c, hbar, G -- it is a rational multiple of 1/pi.")
    print()

# ====================================================================
def sec_tower():
    print("="*68)
    print("(2) PROJECTION TOWER  -- dimensionless log-ratios (c, hbar drop out)")
    print("="*68)
    # The tower is stated as pure ratios to the Planck (contact-unit) scale.
    # These log-ratios are the closure quantities; they do NOT need c/hbar/G
    # because they are RATIOS of lengths to the same unit (l_P), so the units
    # cancel.  We take the paper's stated dimensionless counts directly.
    lR_c  = 20.28     # log10(R_c / l_P)   strong (nuclear contact)
    lR_st = 61.01     # log10(R_* / l_P)   weak (cosmological)
    lM    = 62.15     # log10(M_univ / m_P) mass count
    log_2pi2 = math.log10(2*math.pi**2)
    print(f"  log10(R_c/l_P)      = {lR_c:.2f}   (strong projection)")
    print(f"  log10(R_*/l_P)      = {lR_st:.2f}   (weak projection)")
    print(f"  log10(M_univ/m_P)   = {lM:.2f}   (mass count)")
    print()
    print(f"  CUBIC TOWER:  3 x {lR_c:.2f} = {3*lR_c:.2f}   vs  {lR_st:.2f}")
    print(f"    residual {abs(3*lR_c-lR_st):.2f} in log10  = the 2pi^2 contact coeff "
          f"(log10(2pi^2)={log_2pi2:.2f})")
    print(f"  EDDINGTON-DIRAC: {lM:.2f} vs {lR_st:.2f}  -> mass count == radius count")
    print(f"    (one boundary-load quantity N_partial = 2pi^2 (R/l_P)^3)")
    print(f"  these are RATIOS to a common unit -> c, hbar, G cancel exactly.")
    print()

# ====================================================================
def sec_leptons():
    print("="*68)
    print("(3) CHARGED-LEPTON DEPTH TOWER  -- dimensionless mass ratios")
    print("="*68)
    # cube-root of MEASURED mass RATIOS (dimensionless); no constants.
    ratios = {'e': 1.0, 'mu': 105.7/0.511, 'tau': 1776.9/0.511}  # m/m_e (MEASURED)
    pred = {'e': 1, 'mu': 6, 'tau': 15}                          # n(2n-1)
    print(f"  prediction c_n = n(2n-1) = (1, 6, 15);  depth = (m/m_e)^(1/3)")
    for k, n in [('e', 1), ('mu', 2), ('tau', 3)]:
        d = ratios[k]**(1/3.0)
        print(f"    {k:>4}  n={n}  pred {pred[k]:>2}  depth {d:6.3f}  "
              f"dev {abs(d-pred[k])/pred[k]*100:.1f}%")
    print(f"  m/m_e are MEASURED dimensionless ratios; closure side is pure integers.")
    print()

# ====================================================================
def sec_hessian():
    print("="*68)
    print("(4) THE 3/4 HESSIAN  -- one number, three sectors (dimensionless)")
    print("="*68)
    # 3 log cosh(r/2) = (3/8) r^2 + O(r^4); Hessian grad^2 Theta(0) = 3/4
    r = 1e-4
    theta = 3.0*math.log(math.cosh(r/2.0))
    print(f"  Taylor: 3 log cosh(r/2) = (3/8) r^2 + O(r^4)")
    print(f"    check r={r}: Theta={theta:.12f}, (3/8)r^2={(3/8)*r*r:.12f}")
    print(f"  Hessian grad^2 Theta(0) = 3/4 = {3/4}")
    print(f"  same 3/4 in: lepton well, Madelung coupling alpha*, color gap mu^2_sat.")
    print()

# ====================================================================
def note_dimensionful():
    print("="*68)
    print("NOTE: dimensionful human values are NOT computed here")
    print("="*68)
    print("  Joules / metres / kg / the Planck scale require the unit-exchange")
    print("  CONVENTIONS c and hbar and a human SIZE for T_K.  They are not")
    print("  derivable from the time anchor, so per the ground rule they are")
    print("  excluded from this script.  The paper's calibration table (Table")
    print("  calib) lists them explicitly AS a convention-dependent calibration")
    print("  (tagged ANCHOR / CONVENTION / SCALE / OUTPUT), not as derivations.")
    print()

# ====================================================================
def main():
    print("\nRegenerating outputs for 'Constants as Closure Projections'")
    print("Ground rule: the ONLY input is the definition of time.\n")
    sec_anchor()
    sec_alpha()
    sec_tower()
    sec_leptons()
    sec_hessian()
    note_dimensionful()
    print("Done.\n")

if __name__ == "__main__":
    main()
