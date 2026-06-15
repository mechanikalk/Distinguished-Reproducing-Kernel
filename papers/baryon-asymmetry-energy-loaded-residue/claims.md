# Claim Table: Baryon Asymmetry From Energy-Loaded Closure Residues

Source TeX: `tex/main.tex`

Source PDF: `pdf/baryon_asymmetry_energy_loaded_residue.pdf`

## Role

This working paper isolates a DRK/FPL theorem spine for baryon asymmetry.  The
candidate mechanism is not imported matter/antimatter energy sign, negative
curvature alone, or raw antisymmetric matrix entries.  It is the crossing of:

```text
finite CH2 symmetry/conjugation
  x
nonzero energy-loaded residue-line response.
```

Dependency order:

```text
FPL exact closure
-> selected CH2 branch
-> finite symmetry S(U(3) x U(2))
-> scalar contact residue and selected residue-line absorber
-> energy-loaded residue nondegeneracy
-> conjugation character on the residue line
-> odd residue projection
-> odd curvature-energy insertion
-> baryon/conjugate spectral split
-> bulk threshold selection and conjugate routing
```

## Formal Claims

| ID | Claim | Status | Lean target |
| --- | --- | --- | --- |
| BA.1 | FPL exact non-projective closure supplies a scalar contact residue `R_K(Sigma)=c(Sigma) theta wedge (d theta)^(n-1)`. | imported | `Drk.Papers.NoFreeParameters` |
| BA.2 | If `R_K(Sigma) != 0`, exact closure selects the residue-line absorber `L_R = C R_K(Sigma)`. | imported | `Drk.Papers.NoFreeParameters` |
| BA.3 | The selected CH2 branch has finite compact symmetry `S(U(3) x U(2))`. | imported | `Drk.Papers.FiniteClosureSymmetryCH2` |
| BA.4 | A positive active closure-energy row defines an energy-loaded residue `R_E(psi)=Res_{partial,K}(E_K(psi) rho_psi)`. | definition | future paper module |
| BA.5 | Positive active closure energy cannot be residue-invisible: `E_K(psi) rho_psi >= 0` and not zero implies `R_E(psi) != 0`. | closed locally | future formal positivity/contact-residue theorem |
| BA.6 | Closure conjugation induces an action `C_partial : L_R(psi_B) -> L_R(C psi_B)` on energy-loaded residue lines. | closed locally | finite symmetry plus residue-line interface |
| BA.7 | The scalar contact-volume residue is even under the natural CH2 boundary reflection, so scalar contact volume activates the line but does not by itself force the baryon sign. | closed locally | geometry/contact interface |
| BA.8 | For carrier-textured baryon rows, the total residue-line sign is odd because the rank-three carrier determinant is odd and the scalar contact-volume line is even. | closed locally | determinant-character theorem |
| BA.9 | The baryon odd projection is nonzero: `R_E^-(psi_B) != 0`. | closed locally | future paper module |
| BA.10 | A nonzero odd residue projection sources a non-annihilating minimal odd curvature-energy correction `K_E^- = gamma_E(P_B-P_barB)`. | closed minimally | response-calculus module after math |
| BA.11 | The conjugate two-row spectrum is `lambda_0 +/- eps sqrt(a^2 + beta^2)`, reducing to `lambda_B - lambda_barB = 2 eps gamma_E + O(eps^2)` for the minimal insertion. | closed locally | future paper module |
| BA.12 | At the first exact reclosure bifurcation, no independent scalar threshold drift is allowed, so the split crosses the bulk threshold. | closed locally | downstream spectrum still needed for realized rows |
| BA.13 | The conjugate orientation must be routed to boundary, radiation, instability, or successor-branch residue rather than ignored. | closed at closure-accounting level | downstream route classification |

## Lean First Pass

Do not start Lean until the TeX theorem spine is reviewed.  When ready, the
first formal layer should avoid particle names and use abstract structures:

- a residue line `L_R`;
- a conjugation action on paired residue lines;
- a nonnegative energy-loaded residue functional;
- a positivity axiom/theorem for scalar contact residues;
- an odd projection definition;
- a first-order perturbation lemma for conjugation-odd corrections.

The Lean file should not live inside generalized forces.  It should be its own
future paper module, or a particle/excitation module that imports the finite
symmetry, FPL residue-line, arithmetic, and logic source files only as needed.
