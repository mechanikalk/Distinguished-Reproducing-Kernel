import Drk.Papers.NoFreeParameters.GeneratedConstructionIdentification
import Drk.Papers.NoFreeParameters.ConstructedUniqueness
import Drk.Papers.NoFreeParameters.KernelCompactDuality

/-!
Uniqueness of the complete signed family of the implemented construction.

Both signs are retained as the two components of one family. The full existing
specification determines each maintained kernel and every component of its
whole output on the admitted subtype. Nonzero kernels and nonempty admission
are supplied by the constructed proposals, not additional hypotheses.

This does not identify the compact kernel with the noncompact kernel. It also
does not classify arbitrary evaluation rules or arbitrary closure proposals:
the predicate is the existing specification of the implemented construction.
-/

noncomputable section
namespace Drk.FPL.ConstructedDualUniqueness

open GlobalReturnSuccessor IntrinsicPhaseSuccessor KernelJetCarrier
open ReproductiveSpecificationSymmetry

/-- One kernel for each of the two retained signs. -/
-- Review role: SUPPORT | ConstructedDualUniqueness.KernelFamily
abbrev KernelFamily := Bool → Kernel

/-- The entire produced state, on each sign's admitted subtype. -/
-- Review role: SUPPORT | ConstructedDualUniqueness.StateRule
abbrev StateRule (Index : Type*) := (compact : Bool) →
  {s : State compact Index // GluedAdmitted compact Index s} → State compact Index

/-- The complete pair output at each admitted input, retaining its sign. -/
-- Review role: SUPPORT | ConstructedDualUniqueness.OutputRule
abbrev OutputRule (Index : Type*) := (compact : Bool) →
  {s : State compact Index // GluedAdmitted compact Index s} → Kernel × State compact Index

/-- The original full specification, with one nonzero maintained kernel per sign. -/
-- Review role: MAIN | ConstructedDualUniqueness.SpecifiedFamily
def SpecifiedFamily (Index : Type*) (solution : KernelFamily × StateRule Index) : Prop :=
  ∀ compact, solution.1 compact ≠ 0 ∧
    ∀ s, Specification s.val (solution.1 compact, solution.2 compact s)

/-- The canonical signed kernels and their actual complete successors. -/
-- Review role: SUPPORT | ConstructedDualUniqueness.canonicalFamily
def canonicalFamily (Index : Type*) : KernelFamily × StateRule Index :=
  (fun compact => kernel compact 3,
    fun compact s => (gluedProposal compact Index).successor s.val)

/-- Exact return puts the maintained kernel into the existing output specification. -/
-- Review role: BRIDGE | ConstructedDualUniqueness.canonical_output_satisfies
theorem canonical_output_satisfies (compact : Bool) (Index : Type*)
    (s : {s : State compact Index // GluedAdmitted compact Index s}) :
    Specification s.val
      (kernel compact 3, (gluedProposal compact Index).successor s.val) := by
  have h := actual_output_satisfies s.property
  have hk : gluedKernel compact Index s.val = kernel compact 3 :=
    (exact_return_and_admission h).1
  simpa only [hk] using h

/-- No separate nonzero-kernel or existence premise is needed by the signed family. -/
-- Review role: BRIDGE | ConstructedDualUniqueness.canonicalFamily_specified
theorem canonicalFamily_specified (Index : Type*) :
    SpecifiedFamily Index (canonicalFamily Index) := by
  intro compact
  exact ⟨(gluedProposal compact Index).kernel_ne_zero,
    canonical_output_satisfies compact Index⟩

/-- For each retained sign, exactly one nonzero kernel supports a complete
successor satisfying the existing specification at every admitted input.
The admitted input set is inhabited by the construction itself. -/
-- Review role: MAIN | ConstructedDualUniqueness.exists_unique_kernel
theorem exists_unique_kernel (compact : Bool) (Index : Type*) :
    ∃! K : Kernel, K ≠ 0 ∧
      ∃ F : {s : State compact Index // GluedAdmitted compact Index s} →
          State compact Index,
        ∀ s, Specification s.val (K, F s) := by
  refine ⟨kernel compact 3,
    ⟨(gluedProposal compact Index).kernel_ne_zero,
      (fun s => (gluedProposal compact Index).successor s.val),
      canonical_output_satisfies compact Index⟩, ?_⟩
  intro K hK
  obtain ⟨F, hF⟩ := hK.2
  obtain ⟨s, hs⟩ := (glued_branch compact Index).nonempty
  exact (exact_return_and_admission (hF ⟨s, hs⟩)).1

/-- The existing per-sign rule uniqueness assembles into one unique complete rule. -/
-- Review role: MAIN | ConstructedDualUniqueness.exists_unique_signed_output_rule
theorem exists_unique_signed_output_rule (Index : Type*) :
    ∃! F : OutputRule Index, ∀ compact s, Specification s.val (F compact s) := by
  let actual : OutputRule Index := fun compact s =>
    (kernel compact 3, (gluedProposal compact Index).successor s.val)
  have hactual : ∀ compact s, Specification s.val (actual compact s) :=
    fun compact => canonical_output_satisfies compact Index
  refine ⟨actual, hactual, ?_⟩
  intro F hF
  funext compact
  obtain ⟨G, _, hunique⟩ := ConstructedUniqueness.exists_unique_rule compact Index
  exact (hunique (F compact) (hF compact)).trans
    (hunique (actual compact) (hactual compact)).symm

/-- Every specified signed family equals the canonical kernels and actual rule.
Nonempty admission identifies the maintained kernel at each sign; equality of
the full specified outputs identifies every produced state. -/
-- Review role: MAIN | ConstructedDualUniqueness.specifiedFamily_eq_canonical
theorem specifiedFamily_eq_canonical (Index : Type*)
    (solution : KernelFamily × StateRule Index) (hsolution : SpecifiedFamily Index solution) :
    solution = canonicalFamily Index := by
  apply Prod.ext
  · funext compact
    obtain ⟨s, hs⟩ := (glued_branch compact Index).nonempty
    exact (exact_return_and_admission ((hsolution compact).2 ⟨s, hs⟩)).1
  · obtain ⟨F, _, hunique⟩ := exists_unique_signed_output_rule Index
    have houtputs := (hunique (fun compact s => (solution.1 compact, solution.2 compact s))
      (fun compact => (hsolution compact).2)).trans
        (hunique (fun compact s =>
          (kernel compact 3, (gluedProposal compact Index).successor s.val))
          (fun compact => canonical_output_satisfies compact Index)).symm
    funext compact s
    exact congrArg Prod.snd (congrFun (congrFun houtputs compact) s)

/-- There is exactly one ordered signed kernel family together with its complete
whole-state rule satisfying the existing reproductive specification. -/
-- Review role: MAIN | ConstructedDualUniqueness.exists_unique_specified_family
theorem exists_unique_specified_family (Index : Type*) :
    ∃! solution : KernelFamily × StateRule Index, SpecifiedFamily Index solution :=
  ⟨canonicalFamily Index, canonicalFamily_specified Index,
    fun solution hsolution => specifiedFamily_eq_canonical Index solution hsolution⟩

/-- The two canonical kernels are recovered from each other by the calculated
reciprocal-reflection duality, rather than independent kernel choices. -/
-- Review role: BRIDGE | ConstructedDualUniqueness.canonicalFamily_dual
theorem canonicalFamily_dual (Index : Type*) (compact : Bool) :
    KernelCompactDuality.dual ((canonicalFamily Index).1 compact) =
      (canonicalFamily Index).1 (!compact) :=
  KernelCompactDuality.dual_kernel compact 3

/-- One specified whole output already identifies the opposite signed kernel.
There is no opposite-face output or realization hypothesis. -/
-- Review role: MAIN | ConstructedDualUniqueness.specified_output_determines_dual
theorem specified_output_determines_dual {compact : Bool} {Index : Type*}
    {s next : State compact Index} {K : Kernel}
    (h : Specification s (K, next)) :
    KernelCompactDuality.dual K = kernel (!compact) 3 := by
  have hK : K = kernel compact 3 := (exact_return_and_admission h).1
  rw [hK]
  exact KernelCompactDuality.dual_kernel compact 3

/-- The existing complete specification fixes the return rule for the recovered
opposite kernel as well. Existence and uniqueness are supplied by the actual
construction; neither an opposite-face admission witness nor an independently
chosen rule is a premise. This is not a transport of arbitrary section content
between the different Hilbert carriers. -/
-- Review role: MAIN | ConstructedDualUniqueness.dual_rule_exists_unique
theorem dual_rule_exists_unique {compact : Bool} {Index : Type*}
    {s next : State compact Index} {K : Kernel}
    (h : Specification s (K, next)) :
    ∃! F : {t : State (!compact) Index // GluedAdmitted (!compact) Index t} →
      State (!compact) Index,
      ∀ t, Specification t.val (KernelCompactDuality.dual K, F t) := by
  have hK := specified_output_determines_dual h
  let actual : {t : State (!compact) Index // GluedAdmitted (!compact) Index t} →
      State (!compact) Index := fun t => (gluedProposal (!compact) Index).successor t.val
  have hactual : ∀ t, Specification t.val (KernelCompactDuality.dual K, actual t) := by
    intro t
    rw [hK]
    exact canonical_output_satisfies (!compact) Index t
  refine ⟨actual, hactual, ?_⟩
  intro F hF
  funext t
  exact congrArg Prod.snd (output_unique (hF t) (hactual t))

/-- Any complete specified signed family inherits the same duality relation. -/
-- Review role: BRIDGE | ConstructedDualUniqueness.specifiedFamily_dual
theorem specifiedFamily_dual (Index : Type*)
    (solution : KernelFamily × StateRule Index) (hsolution : SpecifiedFamily Index solution)
    (compact : Bool) :
    KernelCompactDuality.dual (solution.1 compact) = solution.1 (!compact) := by
  rw [specifiedFamily_eq_canonical Index solution hsolution]
  exact canonicalFamily_dual Index compact

end Drk.FPL.ConstructedDualUniqueness
