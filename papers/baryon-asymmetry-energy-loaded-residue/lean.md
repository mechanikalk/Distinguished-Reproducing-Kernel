# Lean Map: Baryon Asymmetry From Energy-Loaded Closure Residues

Planned canonical Lean module:

- Not started.
- Candidate future module: `Drk.Papers.BaryonAsymmetryEnergyLoadedResidue`

Current status: math-first working paper.  Do not formalize until the theorem
spine is reviewed and the residue-line character target is stable.

## Upstream Imports

Likely future imports:

- `Drk.Papers.NoFreeParameters`
- `Drk.Papers.FiniteClosureSymmetryCH2`
- `Drk.Papers.Thermodynamics`
- `Drk.Papers.GeneralizedForces`
- `Drk.Papers.Logic`

## First Formal Layer

Start abstractly:

```text
structure ResidueLinePair :=
  (L_B : Type)
  (L_barB : Type)
  (C_partial : L_B -> L_barB)

EnergyLoadedResidue psi : L_R psi

OddResidueProjection psi_B :=
  (1/2) * (R_E psi_B - C_partial^{-1} (R_E (C psi_B)))
```

Then prove the purely algebraic sign calculation:

```text
R_E psi_B = a_B e_B
R_E (C psi_B) = a_barB e_barB
C_partial^{-1} e_barB = xi e_B
a_barB = a_B
xi = -1
---------------------------------
OddResidueProjection psi_B != 0
```

## Positivity Bridge

The key nontrivial theorem target is:

```text
0 <= f
f not identically zero on active support
----------------------------------------
ResiduePositive f
```

and then:

```text
f = E_K(psi) * rho_psi
ResiduePositive f
----------------------------------------
R_E(psi) != 0
```

This should connect back to the scalar contact residue and residue-line
exhaustion results from `NoFreeParameters`, not be introduced as an arbitrary
particle assumption.

## Perturbation Bridge

After the odd residue theorem is stable, introduce the operator abstraction:

```text
K_E^- = (K_E - C K_E C^{-1}) / 2
```

and prove the algebraic first-order splitting lemma:

```text
a_B = <psi_B, K_E^- psi_B> / <psi_B, psi_B>
lambda_B = lambda_0 + eps a_B + O(eps^2)
lambda_barB = lambda_0 - eps a_B + O(eps^2)
```

The spectral threshold crossing and conjugate routing should remain theorem
targets until the particle/excitation spectrum is developed.
