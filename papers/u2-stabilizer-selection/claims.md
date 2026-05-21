# Claim Table: U2 Stabilizer Selection From CH^2

Source TeX: `tex/main.tex`

Source PDF: `pdf/u2_stabilizer_selection.pdf`

## Role

This working paper is the immediate local-stabilizer consequence of the FPL-selected `CH^2` branch. It does not re-prove exact closure or geometry selection. It imports the FPL result that exact non-projective closure selects `CH^2`, then computes the full compact local reproduction group of a primitive finite interior evaluation.

Dependency order:

```text
exact non-projective FPL closure
-> forced CH^2 branch
-> primitive finite Hermitian local reproduction datum
-> full compact local automorphism group U(2)
-> SU(2) x U(1) compact package modulo Z2
```

## Formal Claims

| ID | Claim | Status | Lean target |
| --- | --- | --- | --- |
| U2.1 | Exact non-projective DRK/FPL closure imports the selected geometry `X = CH^2`. | imported | `Drk.Papers.NoFreeParameters` |
| U2.2 | In the Hermitian projective model, `CH^2` is the negative-line domain in a Hermitian space of signature `(2,1)`, with holomorphic isometry group `PU(2,1)`. | standard/imported geometry | upstream geometry interface |
| U2.3 | A primitive finite interior evaluation `K_x` determines a positive Hermitian local two-frame `E_x`, its unit shell `S(E_x)`, and the Hopf projection `S(E_x) -> P(E_x)`. | definition | `Drk.Papers.U2StabilizerSelection` |
| U2.4 | The centered local reproduction datum is `D_x = (x,E_x,h_x,S(E_x),pi_x)`. | definition | `Drk.Papers.U2StabilizerSelection` |
| U2.5 | The compact automorphism group of `D_x` is `U(E_x) ~= U(2)`. | formalizable theorem | `Drk.Papers.U2StabilizerSelection` |
| U2.6 | The interior point stabilizer in `PU(2,1)` is `U(2)` up to conjugacy. | formalizable after geometry API | `Drk.Papers.U2StabilizerSelection` |
| U2.7 | The ball-model diagonal `K(z,z)=C(1-||z||^2)^(-alpha)` has finite full-rank Hermitian local frame exactly on the interior ball. | formalizable analytic check | upstream/FPL geometry layer |
| U2.8 | A boundary null line retains only the compact quotient-frame residue `U(1)` together with parabolic noncompact data. | formalizable after boundary API | `Drk.Papers.U2StabilizerSelection` |
| U2.9 | Complex geodesics, real slices, boundary circles, and Hopf fibers are partial reproductions, restrictions, or residues of the full local datum, not competing full local symmetries. | theorem target | paper-specific interface |
| U2.10 | `U(2) ~= (SU(2) x U(1))/Z2`. | formalizable group theorem | group/API layer or paper module |
| U2.11 | The gauge reading is an interpretation firewall: the paper exposes the compact `SU(2)`--`U(1)` package but does not derive couplings, charge assignments, electroweak breaking, `SU(3)`, generations, or the full Standard Model. | interpretation | paper prose, not Lean core |

## Lean First Pass

Start with U2.3-U2.5 and U2.10 as an abstract Hermitian two-frame theorem. Treat `CH^2`, `PU(2,1)`, and boundary parabolic stabilizers as imported interfaces until the geometry API is mature enough to state them directly.
