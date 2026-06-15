# Claim Table: The First Arithmetic Shadow of Exact Closure

Source TeX: `tex/main.tex`

Paper: Karl J. Kreder III, "The First Arithmetic Shadow of Exact Closure /
Interpreting 1+1=2 from the Fixed Point Law", standalone interpretive note.

## Role In The FPL Graph

This manuscript does not modify the Fixed Point Law.  It interprets the
existing FPL dimension-forcing chain as the first arithmetic shadow of exact
closure.  The source theorem remains the no-free-parameters result:
exact non-projective closure forces scalar-only residue, rank-one bounded
symmetric geometry, a selected residue-line absorber, exhaustion of the
admissible CR-horizontal boundary response space, and hence `n - 1 = 1`,
`n = 2`, and real dimension `4`.

The paper introduces a closure-numeral interpretation:

- `1_core`: the single non-free closure core direction, read from the
  radial/Reeb/contact direction removed from the CR-horizontal response count;
- `1_resp`: the single admissible residue-line response/absorber;
- `2_cl`: the minimal nondegenerate closed complex dimension forced by FPL;
- `+_cl`: closure-composition of the locked core direction and admissible
  response direction.

Under this interpretation, FPL yields `1_core +_cl 1_resp = 2_cl`, whose
role-forgetting arithmetic shadow is `1 + 1 = 2`.

## Claim Table

| ID | Paper Statement | Informal Role | Likely Lean Target | Dependency |
| --- | --- | --- | --- | --- |
| FAS.1 | FPL is the source theorem; this note is interpretive and does not alter FPL. | Source/interpretation separation | prose guardrail | NFP main theorem |
| FAS.2 | The imported FPL chain gives scalar residue, rank-one ball branch, selected residue-line absorber, boundary response exhaustion, `n - 1 = 1`, and `n = 2`. | Imported source chain | `ImportedFPLDimensionChain` | NFP.8.6, NFP.9.1 |
| FAS.3 | `1_core` names the single non-free closure core direction removed from the boundary response count. | Closure numeral dictionary | `ClosureNumeral.core` | FAS.2 |
| FAS.4 | `1_resp` names the single admissible residue-line response, represented by the selected absorber line. | Closure numeral dictionary | `ClosureNumeral.response` | FAS.2 |
| FAS.5 | `2_cl` names the minimal nondegenerate closed complex dimension forced by FPL. | Closure numeral dictionary | `ClosureNumeral.closedTwo` | FAS.2 |
| FAS.6 | `+_cl` denotes closure-composition of `1_core` and `1_resp` into the selected nondegenerate branch. | Closure operation interpretation | `ClosureNumeral.closureAdd` | FAS.3-FAS.5 |
| FAS.7 | Under the closure-numeral interpretation, `1_core +_cl 1_resp = 2_cl`. | First Arithmetic Shadow Theorem | `first_arithmetic_shadow` | FAS.2-FAS.6 |
| FAS.8 | Forgetting closure-role labels yields the arithmetic shadow `1 + 1 = 2`. | Role-forgetting corollary | `one_plus_one_eq_two_shadow` | FAS.7 |
| FAS.9 | Alternatives `1+1=1`, `1+1=3`, or arbitrary outputs are ruled out by non-projectivity, response exhaustion, and no secondary channels. | No alternative first arithmetic output | `no_alternative_first_arithmetic_output` | FAS.2, FAS.7 |
| FAS.10 | The same FPL source chain gives `dim_R CH^2 = 4`. | Four-dimensional reading | `four_real_dimensions_from_shadow_source` | NFP.13.2 |
| FAS.11 | The first arithmetic shadow and four-real-dimensional branch are two interpretations of the same FPL dimension-forcing chain. | Interpretation unification | `same_source_two_readings` | FAS.7-FAS.10 |

## Proof Structure

1. Import the FPL dimension-forcing chain as source theorem.
2. Emphasize that Peano arithmetic is not imported as a premise.
3. Define the closure-numeral interpretation.
4. Prove the First Arithmetic Shadow:
   - `dim_C E_boundary = n - 1`;
   - the removed `1` is read as `1_core`;
   - `E_boundary = L_R`;
   - `dim_C L_R = 1`, read as `1_resp`;
   - therefore `n = 1_core +_cl 1_resp`;
   - FPL forces `n = 2`, read as `2_cl`.
5. Forget role labels to obtain the ordinary arithmetic shadow `1+1=2`.
6. Use FPL's complex dimension `2` to recover real dimension `4`.
7. State that both readings arise from the same source theorem.

## Formalization Guardrails

- Do not import Peano arithmetic as the source of the paper's claim.
- The ordinary Lean theorem `1 + 1 = 2` may be used only as a role-forgetting
  target, not as the proof source.
- Keep `1_core` and `1_resp` role-distinct before interpretation.
- Do not claim all arithmetic has been derived from FPL.  This paper isolates
  only the first arithmetic shadow.
- Do not modify or restate FPL as if this interpretation were part of the
  source theorem.  FPL proves; this note interprets.
- The no-alternative corollary depends on FPL non-projectivity and boundary
  response exhaustion, not on ordinary numerical exclusion alone.

## Open Formalization Problems

- Decide whether `ClosureNumeral` should be a structure of role labels over
  imported FPL data or a theorem namespace around existing dimension-forcing
  outputs.
- Decide how much of `+_cl` should be formalized as a real operation versus
  kept as interpretation of the equality `n = 2`.
- Connect to `Drk.Papers.NoFreeParameters.Dimension.nat_eq_two_of_sub_one_eq_one`
  without making that arithmetic lemma the conceptual source.
