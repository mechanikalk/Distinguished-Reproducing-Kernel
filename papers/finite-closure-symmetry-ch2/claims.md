# Claim Table: Finite Closure Symmetry On CH^2

Source TeX: `tex/main.tex`

Source PDF: `pdf/finite_closure_symmetry_ch2.pdf`

## Role

This working paper replaces the narrow "U2 is the non-degenerate local
symmetry" framing with a more intrinsic closure-symmetry statement.  The FPL
selection of `CH^2` forces both a rank-three homogeneous carrier, via the
Hermitian projective realization, and a rank-two finite local frame.  Their
compact finite forms are tied by one representative-level scalar normalization.

Dependency order:

```text
FPL exact closure
-> selected CH^2 branch
-> rank-three homogeneous carrier V
-> rank-two finite local frame E_x
-> local U(2) theorem
-> compact rank-three carrier form SU(3)
-> shared determinant constraint
-> S(U(3) x U(2))
```

## Formal Claims

| ID | Claim | Status | Lean target |
| --- | --- | --- | --- |
| FCS.1 | FPL exact representative-level closure imports the selected branch `(Sigma,g_*) ~= CH^2`. | imported | `Drk.Papers.NoFreeParameters` |
| FCS.2 | The projective realization of `CH^2` is the negative-line domain in a Hermitian carrier `V` of signature `(2,1)`. | standard/imported geometry | `Drk.Upstream.Geometry.ComplexHyperbolic` |
| FCS.3 | Since the selected branch is `CH^2`, the homogeneous carrier has complex rank three. | formalizable once FCS.2 exists | `Drk.Papers.FiniteClosureSymmetryCH2` |
| FCS.4 | A finite interior point determines a negative evaluation line `L_x` and a positive rank-two local frame `E_x=L_x^perp`. | formalizable | `Drk.Papers.FiniteClosureSymmetryCH2` |
| FCS.5 | At a finite point, `V=L_x directSum E_x` and `T_x CH^2 ~= Hom(L_x,E_x)`. | formalizable after geometry API | `Drk.Papers.FiniteClosureSymmetryCH2` |
| FCS.6 | The compact automorphism group preserving the centered finite local datum is `U(E_x) ~= U(2)`. | formalizable | `Drk.Papers.FiniteClosureSymmetryCH2` |
| FCS.7 | The interior stabilizer in `PU(2,1)` is `U(2)` up to conjugacy. | geometry theorem target | `Drk.Upstream.Geometry.ProjectiveStabilizer` |
| FCS.8 | The compact determinant-preserving finite form of the rank-three carrier is `SU(3)`. | formalizable as compact-carrier definition/proposition | `Drk.Papers.FiniteClosureSymmetryCH2` |
| FCS.9 | Exact representative-level closure imposes a shared scalar normalization between the rank-three carrier and rank-two local frame. | principle/theorem target | interface first |
| FCS.10 | Under the shared scalar normalization, the compact finite closure symmetry is `S(U(3) x U(2))`. | formalizable | `Drk.Papers.FiniteClosureSymmetryCH2` |
| FCS.11 | `S(U(3) x U(2)) ~= (SU(3) x SU(2) x U(1))/Z_6`. | formalizable group theorem | group/API layer or paper module |
| FCS.12 | The natural `U(2)` and `U(3)` projection quotients constrain closure-response sectors; gauge or field descriptions are downstream coordinate languages, not primitive inputs. | paper/algebra | `Drk.Papers.FiniteClosureSymmetryCH2` |
| FCS.13 | The quotient lattice fixes the normalized residual scalar coordinate `Q = A1/6 + Y2/2 = (A1 + 3Y2)/6`; this is quotient data, not an imported electromagnetic field. | formalizable after quotient-coordinate interface | `Drk.Papers.FiniteClosureSymmetryCH2` |
| FCS.14 | The first quotient residual weights are `0`, `-1`, `2/3`, and `-1/3` for the carrier-singlet/local-frame orientations and fundamental carrier-textured orientations; these are quotient weights only. | formalized as rational identities | `quotientResidualWeight_neutralClass`, `quotientResidualWeight_chargedLeptonClass`, `quotientResidualWeight_upTypeClass`, `quotientResidualWeight_downTypeClass` |

## Lean First Pass

Start with FCS.6, FCS.10, FCS.11, FCS.13, and FCS.14 as abstract
algebraic/Hermitian-frame theorems.  Keep FCS.2, FCS.5, and FCS.7 as imported
geometry interfaces until the complex-hyperbolic projective model is mature.
Treat FCS.9 as the named closure principle whose formal content should
eventually connect back to the FPL scalar-normalization theorem.
