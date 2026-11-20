import Drk.Papers.NoFreeParameters.ConstructedDualUniqueness

open Drk.FPL Drk.FPL.ConstructedDualUniqueness
open GlobalReturnSuccessor KernelJetCarrier IntrinsicPhaseSuccessor

#print axioms canonical_output_satisfies
#print axioms canonicalFamily_specified
#print axioms exists_unique_kernel
#print axioms exists_unique_signed_output_rule
#print axioms specifiedFamily_eq_canonical
#print axioms exists_unique_specified_family
#print axioms canonicalFamily_dual
#print axioms specified_output_determines_dual
#print axioms dual_rule_exists_unique
#print axioms specifiedFamily_dual

-- Nonzero and uniqueness require no separately assumed admitted input,
-- phase, normalization, or equivalence witness, on either sign.
example (compact : Bool) (Index : Type*) :
    ∃! K : Kernel, K ≠ 0 ∧
      ∃ F : {s : State compact Index // GluedAdmitted compact Index s} →
          State compact Index,
        ∀ s, ReproductiveSpecificationSymmetry.Specification s.val (K, F s) :=
  exists_unique_kernel compact Index

-- Identifying a specified family identifies every complete output state,
-- with the supplied indexed section content retained in the source.
example (Index : Type*) (solution : KernelFamily × StateRule Index)
    (h : SpecifiedFamily Index solution) (compact : Bool)
    (s : {s : State compact Index // GluedAdmitted compact Index s}) :
    solution.1 compact = kernel compact 3 ∧
      solution.2 compact s = (gluedProposal compact Index).successor s.val := by
  rw [specifiedFamily_eq_canonical Index solution h]
  exact ⟨rfl, rfl⟩

-- One signed specified event determines the opposite kernel and its complete
-- rule. No specified output on the opposite face is an input to this check.
example {compact : Bool} {Index : Type*} {s next : State compact Index} {K : Kernel}
    (h : ReproductiveSpecificationSymmetry.Specification s (K, next)) :
    KernelCompactDuality.dual K = kernel (!compact) 3 ∧
      ∃! F : {t : State (!compact) Index // GluedAdmitted (!compact) Index t} →
        State (!compact) Index,
        ∀ t, ReproductiveSpecificationSymmetry.Specification t.val
          (KernelCompactDuality.dual K, F t) :=
  ⟨specified_output_determines_dual h, dual_rule_exists_unique h⟩
