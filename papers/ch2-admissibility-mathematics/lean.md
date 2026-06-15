# Lean Map: CH2-Admissibility Of Mathematics

Canonical Lean modules for this paper may eventually live under:

- `Drk.Papers.CH2AdmissibilityMathematics`
- `Drk.Papers.CH2AdmissibilityMathematics.Basic`
- `Drk.Papers.CH2AdmissibilityMathematics.RealityValue`
- `Drk.Papers.CH2AdmissibilityMathematics.Paradox`
- `Drk.Papers.CH2AdmissibilityMathematics.Infinity`
- `Drk.Papers.CH2AdmissibilityMathematics.CuspModels`

## Prospective Imports

The first formal pass should import the logicality paper's abstract layer and
only later specialize to DRK/FPL:

- `Drk.Papers.LogicalityIncompleteness.Basic`
- `Drk.Papers.LogicalityIncompleteness.ValueDomain`
- `Drk.Papers.LogicalityIncompleteness.Admissibility`
- `Drk.Papers.LogicalityIncompleteness.Completeness`
- `Drk.Papers.LogicalityIncompleteness.Paradox`
- `Drk.Papers.NoFreeParameters.Basic`

## Prospective Objects

- `FormalSyntax`: syntax before domain authority is specified.
- `LogicalMathematics`: formal structure bundled with admissibility,
  reproduction, and value preservation for a target domain.
- `Illogicality`: failure of admissibility, closure/reproduction, or both
  relative to a target domain.
- `MetalogicalRelative`: extra-domain construction used diagnostically to
  study or locate a logicality boundary.
- `MetaphysicalSyntax`: extra-domain syntax asserted as though it had
  reality-value.
- `RealizedBranch`: abstract branch with admissible class and reproducing
  operations.
- `CH2Branch`: FPL-selected realized branch, added only after the abstract
  branch interface is stable.
- `CH2AdmissibleInterpretation`: structure-preserving map into the admissible
  class of the CH2 branch.
- `RealityValue`: predicate saying a structure has an admissible
  interpretation into the realized domain preserving the relevant
  mathematical structure.
- `MathematicalParadox`: formal construction whose presentation violates or
  appears to violate a proposed value domain.
- `ParadoxAsMetalogical`: convention/predicate that a paradox is being used
  diagnostically rather than asserted as object-domain authority.
- `WrongGeometryPresentation`: paradox whose formal object becomes coherent
  after an admissible geometric interpretation.
- `CuspWeight`: exponential weight model for a boundary-compressed end.
- `CuspRoom`: weighted countable room/cell in a Hilbert-hotel model.
- `CuspTailVolume`: finite weighted tail sum/integral.

## Prospective Theorems

- `syntax_not_mathematics`
- `illogicality_iff_not_logicality`
- `metalogical_relative_of_boundary_diagnostic`
- `no_independent_formal_value`
- `ch2_admissible_interpretation_preserves_value`
- `realityValue_of_ch2Admissible`
- `ch2_mathematical_existence`
- `authority_split_ch2`
- `paradox_metalogical_relative`
- `paradox_boundary_diagnostic`
- `paradox_resolved_as_geometry`
- `paradox_dissolution_principle`
- `gabriel_horn_wrongGeometry`
- `cusp_tail_volume_finite`
- `hilbert_hotel_cusp_shift`
- `russell_liar_fail_logicality`
- `banach_tarski_no_measure_realityValue`
- `zeno_transition_not_subdivision`
- `godel_nonTransfer_ch2`
- `math_only_exists_in_ch2`

## Near-Term Formalization Path

1. Reuse or import the logicality primitives:
   `ValueDomain`, `Admissible`, `LogicallyReproductive`,
   `FunctionsAsLogicFor`, and `LogicalityIncompleteness`.
2. Define a generic `RealizedBranch` with:
   - a carrier type;
   - an admissible predicate;
   - a reproduction relation/operation;
   - a statement that reproduced outputs remain admissible.
3. Define `AdmissibleInterpretation M R` as a structure-preserving map from a
   formal structure `M` into the admissible class of branch `R`.
4. Define `RealityValue M R` as existence of an admissible interpretation.
5. Define `Illogicality` as failure of admissibility or reproduction.
6. Define `MetalogicalRelative` as diagnostic boundary use without
   object-domain authority.
7. Prove `syntax_not_mathematics` by unfolding failure of admissibility or
   reproduction, then classify the use as metalogical or metaphysical
   depending on whether it is diagnostic or asserted as reality-value.
8. Prove `ch2_mathematical_existence` first for an arbitrary realized branch,
   then instantiate with `CH2Branch`.
9. Prove the authority split as a statement about domain authority, not as a
   computational decidability claim.
10. Define `MathematicalParadox` generically as an attempted construction with
   failed domain authority.
11. Prove the paradox boundary diagnostic from the existing logicality theorem.
12. Add a lightweight exponential cusp model:
    `weight n = C * exp (-alpha * n)` for discrete models and
    `A t = A0 * exp (-m * alpha * t)` for continuous tails.
13. Prove finite weighted sums/tail integrals in whatever real-analysis
    library is available.
14. Model Hilbert's hotel as a shift on weighted rooms, where the shift is an
    admissible boundary-directed contraction rather than flat occupancy.
15. Treat Gabriel's horn at the theorem-schema level first:
    flat infinite-boundary presentation versus finite cusp contact.
16. Keep Russell, liar, Banach--Tarski, Zeno, and Godel examples as prose or
    low-formalization diagnostics until the logicality/paradox interface is
    mature.

## Cusp Model Sketch

Discrete Hilbert-hotel model:

```lean
structure CuspRooms where
  C : Real
  alpha : Real
  C_pos : 0 < C
  alpha_pos : 0 < alpha

def roomWeight (R : CuspRooms) (n : Nat) : Real :=
  R.C * Real.exp (-(R.alpha * (n + 1)))

def shiftRoom (n : Nat) : Nat := n + 1
```

Expected theorem shape:

```lean
theorem shifted_tail_lt_total (R : CuspRooms) :
    (tsum fun n => roomWeight R (shiftRoom n)) <
    (tsum fun n => roomWeight R n) := by
  -- geometric-series/exponential-tail argument
  sorry
```

Continuous cusp-tail model:

```lean
def cuspArea (A0 m alpha t : Real) : Real :=
  A0 * Real.exp (-(m * alpha * t))
```

Expected theorem shape:

```lean
theorem cusp_tail_volume_finite
    {A0 m alpha : Real}
    (hA0 : 0 < A0) (hm : 0 < m) (ha : 0 < alpha) :
    IntegrableOn (fun t => cuspArea A0 m alpha t) (Set.Ici 0) := by
  -- exponential integrability on [0, infinity)
  sorry
```

## Guardrails

- The formal theorem should remain conditional on the prior logicality/FPL
  premises.  Do not encode the capstone slogan as an unconditional theorem of
  Lean's ambient mathematics.
- Do not require every admissible mathematical structure to be a literal
  subset of CH2.  Use interpretations, invariants, and structure-preserving
  maps.
- Treat Hilbert's hotel carefully: the CH2 analogue is not the same flat
  cardinal story.  It is the corresponding countable shift interpreted as a
  weighted cusp contraction.
- Treat Gabriel's horn carefully: the CH2 analogue is not the original
  Euclidean horn, but the mathematical equivalent of an infinite end with
  finite admissible tail/contact data.
- Keep "paradox dissolves" as a theorem schema: either the construction fails
  domain authority or an admissible interpretation removes the contradiction.
- Keep the terminology layered: `Illogicality` names the formal failure;
  `MetalogicalRelative` names a legitimate diagnostic use of an extra-domain
  construction; `MetaphysicalSyntax` names the illegitimate assertion of
  reality-value outside admissibility.
