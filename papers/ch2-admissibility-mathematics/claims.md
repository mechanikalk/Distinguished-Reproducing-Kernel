# Claim Table: CH2-Admissibility Of Mathematics

Source TeX: `tex/main.tex`

Paper: Karl J. Kreder III, "Math Only Exists in CH2 / Logicality,
Reality-Value, and the Dissolution of Paradox", standalone note on
mathematical authority, CH2 admissibility, and paradox diagnostics.

## Role In The FPL Graph

This manuscript extends the logicality/Godel paper to mathematical existence
itself.  Its governing thesis is that mathematics has authority only insofar
as it is logical, and logic requires admissibility and reproduction.  Taking
the DRK/FPL selection of the CH2 branch as the realized admissible domain, the
authoritative part of mathematics is the part that admits a CH2-admissible
interpretation.  Formal constructions outside that domain may remain
metalogical when used diagnostically.  They become metaphysical only when they
claim reality-value without CH2-admissibility.

The paper then treats paradoxes as metalogical boundary diagnostics relative
to logic.  A paradox either fails admissibility, fails reproduction, or reveals
that a formal infinity has been interpreted in the wrong geometry.  Gabriel's
horn and Hilbert's hotel serve as constructive examples: recast as
cusp/boundary-compression phenomena, their apparent contradictions dissolve.

## Claim Table

| ID | Paper Statement | Informal Role | Likely Lean Target | Dependency |
| --- | --- | --- | --- | --- |
| CH2M.1 | Formal syntax is symbols and rules before a value domain is fixed. | Separates syntax from mathematics | `FormalSyntax` | LIT.1 |
| CH2M.2 | Logical mathematics requires admissibility, reproduction, and preservation of logical value. | Defines authoritative mathematics | `LogicalMathematics` | LIT.2-LIT.6 |
| CH2M.3 | Illogicality is failure of admissibility, closure/reproduction, or both. | Formal failure mode | `Illogicality` | CH2M.1-CH2M.2 |
| CH2M.4 | A construction is metalogical relative to a domain when it is used to study or locate that domain's logicality boundary without claiming object-domain authority. | Diagnostic role | `MetalogicalRelative` | CH2M.1-CH2M.3 |
| CH2M.5 | Metaphysical syntax is extra-domain syntax treated as though it had reality-value. | Names the bad assertion | `MetaphysicalSyntax` | CH2M.1-CH2M.4 |
| CH2M.6 | Syntax is not mathematics when it fails admissibility or reproduction; it is metalogical if diagnostic and metaphysical if asserted as reality-value. | First main logical theorem | `syntax_not_mathematics` | CH2M.1-CH2M.5 |
| CH2M.7 | There is no independent formal value once the logical domain is known. | Collapses the third category | prose / optional predicate theorem | CH2M.6 |
| CH2M.8 | A CH2-admissible interpretation embeds a structure into the admissible class of the CH2 closure branch while preserving relevant operations/invariants. | Imports FPL selection | `CH2AdmissibleInterpretation` | DRK/FPL branch data |
| CH2M.9 | Reality-value means interpreted membership in the realized domain preserving the relevant mathematical structure. | Defines mathematical reality-value | `RealityValue` | CH2M.8 |
| CH2M.10 | If mathematical existence requires logical authority and DRK/FPL selects CH2, then genuine mathematics must admit a CH2-admissible interpretation. | CH2 Mathematical Existence Theorem | `ch2_mathematical_existence` | CH2M.2, CH2M.8 |
| CH2M.11 | Once the realized logical domain is known, constructions are either CH2-admissible mathematics or extra-domain syntax with metalogical or metaphysical roles. | Authority split corollary | `authority_split_ch2` | CH2M.10 |
| CH2M.12 | A mathematical paradox is a formal construction that appears to force incompatible claims or destroys the domain conditions giving its outputs value. | Paradox interface | `MathematicalParadox` | LIT.8 |
| CH2M.13 | Paradoxes are metalogical relative to logic in their diagnostic role; formally they expose illogicality if asserted inside the domain. | Paradox vocabulary convention | `paradox_metalogical_relative` | CH2M.3-CH2M.4 |
| CH2M.14 | A paradox with no admissible/reproductive interpretation has no authority for the target domain. | Paradox Boundary Diagnostic | `paradox_boundary_diagnostic` | CH2M.6, CH2M.10 |
| CH2M.15 | If a paradox admits a CH2-admissible interpretation preserving the relevant quantities, it is resolved as geometry. | Dissolution criterion | `paradox_resolved_as_geometry` | CH2M.8, CH2M.14 |
| CH2M.16 | Relative to a known realized logical domain, a paradox cannot remain both authoritative and paradoxical. | Paradox Dissolution Principle | `paradox_dissolution_principle` | CH2M.14-CH2M.15 |
| CH2M.17 | Gabriel's horn is formally valid, metalogical as a boundary diagnostic, and admissibly resolved as cusp compression when retyped. | Infinity example | `gabriel_horn_cusp_resolution` | CH2M.16 |
| CH2M.18 | Hilbert's hotel is formally valid as cardinal syntax and becomes a boundary-directed contraction in a weighted cusp geometry. | Countable-infinity example | `hilbert_hotel_cusp_compression` | CH2M.16 |
| CH2M.19 | Russell and liar paradoxes are metalogical self-reference diagnostics exposing admissibility/reproduction failures. | Self-reference diagnostics | `russell_liar_fail_logicality` | LIT.8, CH2M.14 |
| CH2M.20 | Banach--Tarski has set-theoretic syntax but fails admissible measure reproduction as geometry with reality-value. | Measure diagnostic | `banach_tarski_measure_nonreproduction` | CH2M.14 |
| CH2M.21 | Zeno treats formal subdivision as prior to the realized transition. | Transition diagnostic | `zeno_transition_prior_to_subdivision` | LIT.10 |
| CH2M.22 | Godel non-transfer is metalogical relative to logic and has no target-domain authority where its witness is not admitted and reproduced. | Imports previous paper | `godel_nonTransfer_ch2` | LIT.15 |
| CH2M.23 | Math only exists in CH2. | Capstone slogan | prose theorem / final corollary | CH2M.10-CH2M.11 |

## Proof Structure

1. Start from the logicality framework: syntax, value domains, admissibility,
   and reproduction.
2. Define logical mathematics as syntax with domain authority.
3. Define illogicality as failure of admissibility, closure/reproduction, or
   both.
4. Define metalogical-relative use as diagnostic boundary work without
   object-domain authority.
5. Define metaphysical syntax as extra-domain syntax asserted as
   reality-value.
6. Prove that syntax failing admissibility or reproduction is not mathematics
   for the target domain.
7. Import the DRK/FPL selection of the CH2 branch.
8. Define CH2-admissible interpretation and reality-value.
9. Prove the CH2 Mathematical Existence Theorem.
10. Derive the authority split: CH2-admissible mathematics or extra-domain
   syntax with metalogical/metaphysical roles.
11. Define mathematical paradox as failed domain-authority presentation.
12. State the paradox vocabulary convention: metalogical names the diagnostic
   role; illogicality names the formal failure.
13. Prove the Paradox Boundary Diagnostic.
14. Derive the Paradox Dissolution Principle: a paradox cannot remain both
   authoritative and paradoxical relative to a known realized logical domain.
15. Treat infinity as the first test case: a formal infinity needs an
   admissible geometry before it can claim reality-value.
16. Recast Gabriel's horn as a cusp/boundary-compression phenomenon.
17. Recast Hilbert's hotel as a weighted cusp shift rather than flat
   occupancy contradiction.
18. Classify Russell, liar, Banach--Tarski, Zeno, and Godel non-transfer as
   metalogical diagnostics of admissibility/reproduction failure or
   wrong-geometry readings.
19. Conclude that only CH2-admissible mathematics has authoritative existence.

## Formalization Guardrails

- Do not formalize "Math only exists in CH2" as a bare slogan.  Formalize it
  as a conditional theorem: if mathematical existence requires logical
  authority, if logical authority requires admissibility and reproduction, and
  if FPL selects CH2 as the realized branch, then authoritative mathematics
  requires a CH2-admissible interpretation.
- Keep "CH2-admissible interpretation" broad enough to include kernels,
  operators, spectra, bundles, quotients, residues, projections, and
  measurement shadows.  It should not mean "literal subset of CH2" in every
  case.
- Preserve the distinction between formal failure and expository
  classification.  Formally, failed admissibility or reproduction is
  illogicality.  In prose, paradoxes can be called metalogical relative to
  logic when they are used as boundary diagnostics.
- Preserve the distinction between rejected paradoxes and resolved paradoxes:
  some fail admissibility outright, while Gabriel's horn and Hilbert's hotel
  are better treated as wrong-geometry presentations of admissible
  boundary-compression structure.
- Do not deny the formal theorems of set theory, measure theory, or Godel
  arithmetic.  The claim is about domain authority and reality-value, not
  about whether the syntax can be derived inside a formal calculus.
- Treat "formal value" as ill-defined once the logical domain is known.  Any
  residual use outside the domain is metalogical only when diagnostic, and
  metaphysical when asserted as reality-value.
- In Lean, keep the CH2 branch abstract at first.  The first pass should
  depend only on an interface for a realized admissible branch, then specialize
  to FPL-selected CH2 later.
- For Gabriel's horn and Hilbert's hotel, formalize the finite weighted/cusp
  calculations separately from the philosophical interpretation.

## Open Formalization Problems

- Decide whether `RealityValue` should be a predicate on structures, a bundled
  interpretation map, or a typeclass requiring an admissible interpretation.
- Decide how much of CH2 cusp geometry should be imported from a future
  geometric library versus encoded as a lightweight weighted model.
- Decide whether paradox diagnostics should be encoded as data of a failed
  admissibility/reproduction proof or as a theorem schema over arbitrary
  formal constructions.
- Connect the paper to the logicality/Godel Lean module only after the
  logicality primitives stabilize.
