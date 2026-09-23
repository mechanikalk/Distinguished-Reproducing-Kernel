#!/usr/bin/env python3
"""
regenerate_tables.py
====================================================================
Regenerates every numerical table in

    "The Periodic Table as a Compact-Dual Band Transform"
    (papers/periodic-table-compact-dual/tex/main.tex)

The script mirrors the paper section by section. Each function corresponds
to a derived object or table in the manuscript and prints it in a form that
matches the LaTeX. No external dependencies (pure standard library); all
"constants" used are the closure-derived values stated in the paper.

Sections:
  S3  Compact dual: band tower (eigenvalues, degeneracies)
  S4  Capacities  ->  Table: capacities 2(l+1)^2 and sub-piece decomposition
  S4  Static screening: one- and two-response Schur identity checks
  S5  Filling energy E(n,k) and the fill        ->  Table tab:fill
  S5  The 4s/3d decisive comparison (proof of thm:madelung)
  S6  Bare coupling-strength sensitivity        ->  Table tab:alpha
  S6  Thermodynamic alpha*(beta) landmarks

SCOPE: this script implements the BARE specialization R_F=0 and checks the
one- and two-response Schur screening identities. It reproduces the paper's
tables tab:fill and tab:alpha and verifies the fill through period 5 (Xe,
Z=54). It does not generate the physical occupied response vectors r_a, their
Gram packets M_F, or the relaxation operator Pi_F, so it does not test the
screened 4f/5f ordering or a screened alpha interval.
====================================================================
"""

import math
from fractions import Fraction

# --------------------------------------------------------------------
# Closure-derived inputs (NOT fitted; each is stated/derived in the paper)
# --------------------------------------------------------------------
ALPHA_STAR = 0.78          # room-temperature coupling 3/4 * c(beta), single value (S6)
ALPHA_FROZEN = 0.75        # frozen (T->0) intrinsic radial Hessian grad^2 Theta(0)=3/4

# Closure level / band relations (S3, S5)
def s_label(n, k):         return n + k + 1          # CH^2 discrete-series label
def Lambda(n, k):          return s_label(n, k) * (s_label(n, k) + 2)   # band eigenvalue s(s+2)
def ell(n, k):             return n + k              # CP^2 band index (bridge l = n+k)
def degeneracy(l):         return (l + 1) ** 2       # CP^2 band degeneracy (l+1)^2
def shell_capacity(l):     return 2 * degeneracy(l)  # with spin doublet: 2(l+1)^2
def subpiece_capacity(k):  return 2 * (2 * k + 1)    # angular sub-piece 2(2k+1) = s,p,d,f

def node_coupling(n):      return n + 1              # w_n = (n+1), from (1-rho^2)^-2 (S4)

# Thermodynamic dressing (S6): alpha*(beta) = 3/4 * c(beta)
def cosh_depth(beta):      return math.sqrt((3 * beta - 5) / (3 * beta - 8))   # c(beta)
def alpha_of_beta(beta):   return ALPHA_FROZEN * cosh_depth(beta)
BETA_G = 8.0 / 3.0         # shell-core crossover

# --------------------------------------------------------------------
# Filling energy  (Definition, S5):  E(n,k) = s - alpha* Z (n+1)/[s(s+2)]
# --------------------------------------------------------------------
def fill_energy(n, k, Z, alpha=ALPHA_STAR):
    s = s_label(n, k)
    return s - alpha * Z * node_coupling(n) / (s * (s + 2))

def screened_fill_energy(n, k, Z, gamma_F, alpha=ALPHA_STAR):
    """E_F = s - alpha Z (n+1) gamma_F for a supplied screened matrix element."""
    return s_label(n, k) - alpha * Z * node_coupling(n) * gamma_F

def one_response_screen_factor(eta):
    """Normalized one-response Schur residual: 1 - eta."""
    return 1 - eta

def two_response_screen_factor(a, b, c):
    """Normalized three-response determinant divided by the occupied 2x2 determinant.

    a=<r1,r2>, b=<r1,e>, c=<r2,e> for a real unit-diagonal test packet.
    """
    determinant = 1 - a * a - b * b - c * c + 2 * a * b * c
    return determinant / (1 - a * a)

def two_response_schur_direct(a, b, c):
    """Direct 2x2 Schur calculation of the same normalized residual."""
    return 1 - (b * b - 2 * a * b * c + c * c) / (1 - a * a)

SPDF = "spdfgh"

def all_modes(max_s=9):
    """All (n,k) modes up to closure level max_s, n=radial nodes, k=angular."""
    modes = []
    for s in range(1, max_s + 1):
        for k in range(s):            # k = 0..s-1, n = s-1-k
            modes.append((s - 1 - k, k))
    return modes

def spectroscopic_label(n, k, prior):
    """Name like 1s,2p,3d using count of same-k orbitals already filled."""
    cnt = sum(1 for (nn, kk) in prior if kk == k) + 1
    return f"{k + cnt}{SPDF[k]}"

def run_fill(Z_max=86, alpha=ALPHA_STAR):
    """Fill lowest-E orbital at the running Z; return list of dicts."""
    modes = all_modes(9)
    filled, N, seq = set(), 0, []
    while N < Z_max:
        best, bestE = None, math.inf
        for (n, k) in modes:
            if (n, k) in filled:
                continue
            e = fill_energy(n, k, N + 1, alpha)
            if e < bestE - 1e-12:
                bestE, best = e, (n, k)
        n, k = best
        cap = subpiece_capacity(k)
        seq.append(dict(nk=best, lab=spectroscopic_label(n, k, [d['nk'] for d in seq]),
                        s=s_label(n, k), Lam=Lambda(n, k), cap=cap,
                        Z0=N + 1, Z1=N + cap, E=bestE))
        filled.add(best)
        N += cap
    return seq

# ====================================================================
# S3 / S4 :  Band tower and shell capacities
# ====================================================================
def section_capacities():
    print("=" * 68)
    print("S3-S4  BAND TOWER AND SHELL CAPACITIES")
    print("       eigenvalue l(l+2), degeneracy (l+1)^2, capacity 2(l+1)^2")
    print("=" * 68)
    print(f"  {'l':>2} {'eigval l(l+2)':>14} {'deg (l+1)^2':>12} {'capacity 2(l+1)^2':>18}")
    for l in range(4):
        print(f"  {l:>2} {l*(l+2):>14} {degeneracy(l):>12} {shell_capacity(l):>18}")
    print()
    print("  capacity = sum of sub-pieces 2(2k+1)  [check 2(l+1)^2 = sum_{k=0}^l 2(2k+1)]:")
    for l in range(4):
        parts = [subpiece_capacity(k) for k in range(l + 1)]
        names = "+".join(f"{SPDF[k]}({subpiece_capacity(k)})" for k in range(l + 1))
        ok = "OK" if sum(parts) == shell_capacity(l) else "MISMATCH"
        print(f"    l={l}: {names} = {sum(parts)}  (= 2(l+1)^2 = {shell_capacity(l)})  {ok}")
    print()

# ====================================================================
# S5 :  Table tab:fill  -- the filling sequence
# ====================================================================
def table_fill():
    print("=" * 68)
    print(f"S5  TABLE tab:fill   filling sequence at alpha* = {ALPHA_STAR}")
    print("=" * 68)
    seq = run_fill(Z_max=54)   # through period 5 (matches the LaTeX table)
    print(f"  {'orbital':>7} {'(n,k)':>7} {'s':>2} {'Lam':>4} {'cap':>4} {'Z range':>9} {'E@choose':>9}")
    for d in seq:
        n, k = d['nk']
        nk = f"({n},{k})"
        zr = f"{d['Z0']}-{d['Z1']}"
        print(f"  {d['lab']:>7} {nk:>7} {d['s']:>2} {d['Lam']:>4} "
              f"{d['cap']:>4} {zr:>9} {d['E']:>9.3f}")
    print()

# ====================================================================
# S5 :  Theorem (filling order) -- the 4s/3d decisive comparison
# ====================================================================
def proof_4s_3d():
    print("=" * 68)
    print("S5  PROOF of thm:madelung -- decisive 4s vs 3d comparison at Z=19")
    print("=" * 68)
    # 4s = (n=3,k=0); 3d = (n=0,k=2)
    E4s = fill_energy(3, 0, 19)
    E3d = fill_energy(0, 2, 19)
    print(f"  E(4s) = 4 - {ALPHA_STAR}*19*4/24 = {E4s:.3f}")
    print(f"  E(3d) = 3 - {ALPHA_STAR}*19*1/15 = {E3d:.3f}")
    print(f"  E(4s) < E(3d) ? {E4s < E3d}  -> 4s fills before 3d   [Loewdin's challenge]")
    print()

# ====================================================================
# S5 :  Full Madelung order and noble-gas closures
# ====================================================================
def section_full_order():
    print("=" * 68)
    print("S5  BARE FILL ORDER AND NOBLE-GAS CLOSURES")
    print("=" * 68)
    seq = run_fill(Z_max=86)
    order = " ".join(d['lab'] for d in seq)
    print(f"  BARE model order : {order}")
    print(f"  real Madelung    : 1s 2s 2p 3s 3p 4s 3d 4p 5s 4d 5p 6s 4f 5d 6p 7s 5f 6d 7p")
    # noble-gas closures = Z after each np subshell (and He after 1s)
    closures = [d['Z1'] for d in seq if d['lab'][1] == 'p']
    closures = [2] + closures
    print(f"  np / 1s closures (bare model): {sorted(set(closures))[:6]}")
    print(f"  noble gases (real)           : [2, 10, 18, 36, 54, 86]")
    print()
    print("  NOTE: this is the BARE (unscreened) fill. It is correct through")
    print("  period 5 (Xe, Z=54) but OMITS the 4f/5f blocks, closing period 6 at 72.")
    print("  Testing 6s/4f/5d requires the occupied vectors r_a and Gram packets M_F;")
    print("  their physical band values are NOT implemented here.")
    print("  This script reproduces the bare fill and the tables tab:fill / tab:alpha.")
    print()

# ====================================================================
# S4 :  Static screening as compact-dual Schur residuals
# ====================================================================
def section_screening_identities():
    print("=" * 68)
    print("S4  STATIC SCREENING IDENTITIES (GRAM/SCHUR CHECKS)")
    print("=" * 68)

    eta = Fraction(1, 4)
    one = one_response_screen_factor(eta)
    print(f"  one occupied response: eta={eta} -> gamma/d = 1-eta = {one}")

    a, b, c = Fraction(1, 5), Fraction(3, 10), Fraction(2, 5)
    by_determinant = two_response_screen_factor(a, b, c)
    by_schur = two_response_schur_direct(a, b, c)
    assert by_determinant == by_schur
    print("  two occupied responses (identity-check packet):")
    print(f"    overlaps (a,b,c)=({a},{b},{c})")
    print(f"    det(M_12i)/det(M_12) = {by_determinant}")
    print(f"    1 - b^T M_12^-1 b   = {by_schur}  [EXACT MATCH]")
    print("  These values test the invariant identities; they are not atomic inputs.")
    print()

# ====================================================================
# S6 :  Thermodynamic alpha*(beta) and the single room-temp value
# ====================================================================
def section_alpha_thermo():
    print("=" * 68)
    print("S6  THERMODYNAMIC COUPLING  alpha*(beta) = 3/4 * c(beta)")
    print(f"     single room-temperature value used throughout: alpha* = {ALPHA_STAR}")
    print("=" * 68)
    print(f"  shell-core crossover beta_G = 8/3 = {BETA_G:.4f}")
    print(f"  {'beta':>6} {'c(beta)':>9} {'alpha*=3/4 c':>13}")
    for beta in [3.0, 4.0, 8.0, 20.0, 1e6]:
        b = "inf" if beta > 1e5 else f"{beta:.1f}"
        print(f"  {b:>6} {cosh_depth(beta):>9.4f} {alpha_of_beta(beta):>13.4f}")
    print("  (cold regime beta large -> c -> 1 -> alpha* -> frozen 3/4)")
    print()

# ====================================================================
# S6 :  Table tab:alpha  -- bare coupling-strength sensitivity
# ====================================================================
def table_bare_alpha_sensitivity():
    print("=" * 68)
    print("S6  TABLE tab:alpha   BARE fill-order sensitivity to alpha*")
    print("=" * 68)
    for alpha in [0.4, 0.78, 1.2]:
        seq = run_fill(Z_max=30, alpha=alpha)
        order = " ".join(d['lab'] for d in seq[:9])
        print(f"  alpha*={alpha:<4}: {order}")
    print("  These are R_F=0 examples, not a screened ordering window.")
    print()

# ====================================================================
def main():
    print("\nRegenerating tables for "
          "'The Periodic Table as a Compact-Dual Band Transform'\n")
    section_capacities()
    section_screening_identities()
    table_fill()
    proof_4s_3d()
    section_full_order()
    section_alpha_thermo()
    table_bare_alpha_sensitivity()
    print("Done.\n")

if __name__ == "__main__":
    main()
