# Lean Map: Logicality Incompleteness And Physical Admissibility

Canonical Lean modules for this paper may eventually live under:

- `Drk.Papers.LogicalityIncompleteness`
- `Drk.Papers.LogicalityIncompleteness.Basic`
- `Drk.Papers.LogicalityIncompleteness.Admissibility`
- `Drk.Papers.LogicalityIncompleteness.Completeness`
- `Drk.Papers.LogicalityIncompleteness.Paradox`
- `Drk.Papers.LogicalityIncompleteness.DRKSpecialization`

## Prospective Encodings

- `FormalConsequenceSystem`: optional inadequate comparison layer for ordinary
  `Cl_L(A)` notation.
- `LogicalClosureDatum`: bundled primitive datum whose displayed form is
  `T_B^log(Lambda) = (B, Lambda')`, with `B` as the reproduced logical basis,
  `B` properly contained in `Lambda`, `Lambda` as the whole candidate logical
  state, `Lambda'` as the produced logical state, and `B` properly contained
  in `Lambda'`.
- `LogicalBasis`: reproduced basis object.
- `LogicalState`: candidate/admitted logical state.
- `GeneratedAdmitted`: theorem-generated status proving that `Lambda` carries
  `B` properly and lies in the generated arena of `T_B^log`.
- `LogicalClosureTransform`: DRK-mirror operation
  `T_B^log(Lambda) = (B, Lambda')`.
- `reproduction_fromLogicalAuthority`: theorem saying that every admitted
  logical state must close to a produced logical state that is also admitted
  over the same basis.
- `admissibility_fromLogicalDatum`: theorem extracting input admissibility from
  the primitive datum.
- `generatedAdmissibility_fromDatum`: theorem extracting `B < Lambda` and
  `Lambda in Dom(T_B^log)` from the primitive datum.
- `basisReproduction_fromLogicalDatum`: theorem extracting basis reproduction
  and non-exhaustion of the produced state from the primitive datum.
- `FunctionsAsLogicFor`: bundled condition combining whole-state
  admissibility and completeness.
- `BasisExhaustedClosure`: proposition saying the produced logical state is
  exhausted by the reproduced logical basis and therefore carries no
  inferential degree of freedom beyond it.
- `LogicalNondegenerate`: predicate saying some admissible closure event
  reproduces the basis while producing inferential content beyond it.
- `ParadoxRelativeTo`: diagnostic object showing admissibility or completeness
  failure.
- `GodelWitnessState`: candidate state containing a Godel witness together
  with the status the objection asks the target domain to recognize.
- `AuthorityConditions`: theorem-level structure proving that a
  witness-state/argument is admitted and reproduced for a target value
  structure.
- `PriorAdmissibleClass`: the DRK branch state class selected by
  maintained-kernel and cutoff/residue tests before realized evaluation.
- `RealizedPhysicalDomain`: abstract physical target domain with prior
  admissible class and exact reproduction rule.
- `InterpretedAdmission`: theorem-level status induced by an interpretation
  into a physical admissible class.
- `RealizedExists`: predicate for membership in the admissible-reproduced
  domain of a realized physical target.

## Prospective Theorems

- `admissibility_lemma`
- `admissibility_fromLogicalDatum`
- `basisReproduction_fromLogicalDatum`
- `ordinaryConsequence_below_logicalClosure`
- `completeness_iff_logicallyReproductive`
- `logicality_theorem`
- `wholeStateAdmissibility_fixed`
- `uniqueLogicalClosure_fromDatum`
- `logicalClosure_drkMirror`
- `logical_nonDegeneracy`
- `kernel_basis_mirror`
- `logicality_incompleteness`
- `godel_nonTransfer`
- `formalDRK_nonTransfer`
- `paradox_indicts_logicality`
- `admissibility_precedes_realizedClosure`
- `logicality_reality_equivalence`
- `reality_as_realizedLogicality`
- `existence_implies_logicality`
- `interpreted_formal_systems_inherit_admissibility`
- `logic_must_produce_logic_for_branch`

## DRK Specialization Targets

The final specialization should be parameterized by existing FPL closure
premises rather than rebuilding them:

- `Drk.Papers.Common`
- `Drk.Papers.Common.Reproduction`
- `Drk.Papers.NoFreeParameters`
- `Drk.Papers.NoFreeParameters.Basic`

Likely existing or near-existing objects:

- `ExactClosedState`
- `ExactFixedPoint`
- `RealizedExactClosureTransform`
- `ExactClosedState` domain/admissibility fields
- `T_K(Sigma) = (K, Sigma')` as the realized closure equation

## Near-Term Formalization Path

1. Encode `LogicalClosureDatum` around the primitive displayed form
   `T_B^log(Lambda) = (B, Lambda')`, including the proper-containment fields
   `B < Lambda` and `B < Lambda'`.
2. Prove `admissibility_fromLogicalDatum`.
3. Prove `basisReproduction_fromLogicalDatum`.
4. Prove `ordinaryConsequence_below_logicalClosure`.
5. Prove whole-state admission as a theorem-generated status from the datum,
   not as an additional primitive field.
6. Prove reproduction from logical authority: admitted inputs must close to
   admitted produced states over the same basis.
7. Prove `admissibility_lemma`: a candidate not admitted over `B` has no
   logical authority for `Lambda` over `B`.
8. Prove independence of admissibility and reproduction with a minimal finite
   countermodel pair.
9. Prove the three core results:
   `admissibility_lemma`, `completeAsLogic_iff_reproductive`, and
   `logicality_theorem`.
10. Prove `wholeStateAdmissibility_fixed`: pointwise repair does not rescue a
   failed whole-state candidate without changing the datum.
11. Prove `uniqueLogicalClosure_fromDatum`.
12. Prove `basisExhaustedClosure`: the basis-level case where the output state
   is exhausted by the reproduced logical basis carries no generated
   inferential content.
13. Prove `logical_nonDegeneracy`: generativity requires a closure event whose
    output is not equivalent to the basis.
14. Prove `kernel_basis_mirror`: physical response beyond `K` corresponds to
    logical consequence beyond `B`.
15. Prove `logicality_incompleteness`.
16. Add `GodelWitnessState` and prove `godel_nonTransfer` as an admissibility /
    reproduction failure theorem for target domains.
17. Add ordinary `FormalConsequenceSystem` / `Cl` notation only as a
    comparison layer when connecting to standard proof calculus language.
18. Add a minimal paradox diagnostic theorem.
19. Introduce `RealizedPhysicalDomain`, `PriorAdmissibleClass`, and
    interpreted admission as theorem-level structure for the physical theorem
    layer.
20. Prove `logicality_reality_equivalence` by unfolding interpreted
    whole-state admissibility.
21. Encode `RealizedExists` as survival of admissibility and exact
    reproduction.
22. Prove `existence_implies_logicality` from
    `logicality_reality_equivalence`.
23. Only then connect to DRK via an interpretation map into the prior
    admissible class and realized `Dom(T_K)`.

## Uniqueness Scope

The uniqueness result should be encoded as relative determination:

- fixed candidate logical state `Lambda`;
- fixed basis `B`;
- fixed closure transform.

It should not be formalized as uniqueness among all conceivable logical
systems.  Changing the basis, closure transform, or candidate state changes
the data of the theorem.

## Logical Nondegeneracy Scope

The logical nondegeneracy theorem should mirror DRK notation directly:

- physical: `T_K(Sigma) = (K, Sigma')`;
- logical: `T_B_log(Lambda) = (B, Lambda')`;
- degenerate logical closure: `Lambda'` is equivalent to `B`;
- nondegenerate logical closure: `Lambda'` reproduces `B` but is not exhausted
  by `B`.

Do not formalize this as the claim that every equality `Cl_L(A)=A` is sterile.
A fully closed theory/domain can satisfy `Cl_L(D)=D` in a healthy way.  The
sterile case is basis-level closure with no inferential degrees of freedom
beyond the reproduced logical basis.

## Godel Non-Transfer Scope

The Godel theorem itself should not be formalized as false or invalid.  The
formalization target is narrower:

- a Godel witness begins as a formal/metatheoretic sentence;
- target authority requires assembling the relevant witness-state and proving
  that this whole state is admissible for the target;
- if the witness-state or its asserted status is not admitted and reproduced
  in that target, the transfer argument fails logicality;
- the same pattern applies to formal DRK axiomatizations: a Godel sentence
  about the formal calculus is not a physical state, transition, or
  exact-closure failure unless the interpreted witness passes the DRK premise.

## DRK Anti-Circularity Scope

Physical completeness should be formalized against a prior admissible class
selected by maintained-kernel and cutoff/residue tests.  The realized
transform is asserted only after that test:

- `PriorAdmissibleClass K Sigma`;
- convergence/stable-residue theorem;
- construction of `T_K Sigma`;
- uniqueness/preservation of the returned closed state.

## Logicality-Reality Equivalence Scope

The final equivalence should be formalized generically before specializing to
DRK:

- introduce a physical target `R`;
- introduce a prior admissible class `A_R`;
- introduce an interpretation `Interp_R : Sent L -> R`;
- prove interpreted admission directly as the theorem-generated status
  `Interp_R Lambda subset A_R`;
- prove that logical reproduction under this interpretation is equivalent to
  preservation of `A_R` by interpreted consequences.

This theorem should not be phrased as a loose identity between syntax and
reality.  It is an equivalence under interpretation: logicality and physical
admissibility are the same preservation constraint.

## Existence Implies Logicality Scope

The final corollary should be encoded as a statement about realized existence,
not syntactic decidability:

- `RealizedExists R x` means `x` belongs to the admissible-reproduced domain;
- for states, this requires prior admissibility;
- for transitions/outputs, this requires production by the exact reproducing
  rule from admissible data;
- conclude that realized existence witnesses logicality for the domain.
