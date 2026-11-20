import Drk.Papers.NoFreeParameters.GeneratedSectionPresentations

/-! Identification and recursion of the full generating specification.
The companion constraints and coefficient-retaining section evaluation give
the unique whole output and its equivalence with the actual presentation limit. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ReproductiveSpecificationSymmetry

open Matrix Filter Topology GlobalReturnSuccessor IntrinsicPhaseSuccessor
open KernelJetCarrier KernelSectionTransport CarriedAnchorFrame CommutatorSelection
open GeneratedSectionPresentations ActualSuccessorCovariance

/-- All output fields are specified from the same carried data. The companion
is quantified and uniquely constrained, rather than given as an extra input. -/
-- Review role: MAIN | ReproductiveSpecificationSymmetry.Specification
def Specification {compact : Bool} {Index : Type*}
    (s : State compact Index) (y : Kernel × State compact Index) : Prop :=
  GluedAdmitted compact Index s ∧ ∃ μ : Vec,
    (∑ i, star (s.direction i) * μ i) = 0 ∧
    (!![s.direction 0, μ 0; s.direction 1, μ 1]).det = s.phase ∧
    y.1 = (fun z w => s.kernelIn ((tangentGenerator s.direction μ).mulVec z)
      ((tangentGenerator s.direction μ).mulVec w)) ∧
    y.2.kernelIn = y.1 ∧
    y.2.phase = s.phase ∧
    y.2.direction = (tangentGenerator s.direction μ).mulVec s.direction ∧
    ∀ (i : Index) (p : Expansion compact (s.content i)),
      (y.2.content i : Section) = Finsupp.linearCombination ℂ
        (fun w => kernelSection compact 3 ((tangentGenerator s.direction μ).mulVec w)) p.val

/-- The defining relation determines a unique whole output, including every
indexed section. No covariance or action-identification premise is used. -/
-- Review role: MAIN | ReproductiveSpecificationSymmetry.output_unique
theorem output_unique {compact : Bool} {Index : Type*} {s : State compact Index}
    {x y : Kernel × State compact Index} (hx : Specification s x)
    (hy : Specification s y) : x = y := by
  rcases hx with ⟨hs, μ, ho, hdet, hk, hi, hp, hd, hc⟩
  rcases hy with ⟨_, ν, ho', hdet', hk', hi', hp', hd', hc'⟩
  have hμ := companion_unique s.phase hs.2.2 ho hdet
  have hν := companion_unique s.phase hs.2.2 ho' hdet'
  rw [hμ] at hk hd hc
  rw [hν] at hk' hd' hc'
  apply Prod.ext (hk.trans hk'.symm)
  apply state_ext (hi.trans ((hk.trans hk'.symm).trans hi'.symm))
    (hp.trans hp'.symm) (hd.trans hd'.symm)
  funext i
  apply Subtype.ext
  obtain ⟨p⟩ := expansion_nonempty compact (s.content i)
  exact (hc i p).trans (hc' i p).symm

/-- The existing evaluated construction satisfies the independently stated
relation. The candidate companion is supplied by its already calculated frame. -/
-- Review role: BRIDGE | ReproductiveSpecificationSymmetry.actual_output_satisfies
theorem actual_output_satisfies {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    Specification s (gluedKernel compact Index s, (gluedProposal compact Index).successor s) := by
  refine ⟨hs, companion s.phase s.direction, companion_orthogonal _ _,
    frame_det s.phase hs.2.2, rfl, rfl, rfl, rfl, ?_⟩
  intro i p
  exact (transported_expansion compact (stateGenerator s) (s.content i) p).symm

/-- The independent full specification is exactly the admitted graph of the
same actual action, rather than an extra class of admissible outputs. -/
-- Review role: BRIDGE | ReproductiveSpecificationSymmetry.specification_iff_actual_output
theorem specification_iff_actual_output {compact : Bool} {Index : Type*}
    (s : State compact Index) (y : Kernel × State compact Index) :
    Specification s y ↔ GluedAdmitted compact Index s ∧
      (gluedProposal compact Index).action s = some y := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    have he := output_unique (actual_output_satisfies h.1) h
    exact congrArg some he
  · rintro ⟨hs, hout⟩
    have he : (gluedKernel compact Index s, (gluedProposal compact Index).successor s) = y :=
      Option.some.inj hout
    exact he ▸ actual_output_satisfies hs

/-- The relation reproduces exactly K and renews admission of the whole state. -/
-- Review role: BRIDGE | ReproductiveSpecificationSymmetry.exact_return_and_admission
theorem exact_return_and_admission {compact : Bool} {Index : Type*}
    {s : State compact Index} {y : Kernel × State compact Index}
    (h : Specification s y) : y.1 = kernel compact 3 ∧ GluedAdmitted compact Index y.2 := by
  have he := output_unique h (actual_output_satisfies h.1)
  rw [he]
  exact ⟨exact_kernel_return compact Index s.phase s.direction h.1.2.1 h.1.2.2
    (own_sector compact Index h.1), glued_step_admitted compact Index h.1⟩

/-- Nonempty solutions, a unique successor, exact renewed carriage, and a
predecessor all follow for this same independently specified relation. -/
-- Review role: MAIN | ReproductiveSpecificationSymmetry.recursive_specification
theorem recursive_specification (compact : Bool) (Index : Type*) :
    (∃ s : State compact Index, GluedAdmitted compact Index s) ∧
    (∀ s : State compact Index, GluedAdmitted compact Index s → ∃! y, Specification s y) ∧
    (∀ (s : State compact Index) y, Specification s y →
      y.1 = kernel compact 3 ∧ GluedAdmitted compact Index y.2) ∧
    (∀ s : State compact Index, GluedAdmitted compact Index s →
      ∃ p, Specification p (kernel compact 3, s)) := by
  refine ⟨(glued_branch compact Index).nonempty, ?_, ?_, ?_⟩
  · intro s hs
    exact ⟨_, actual_output_satisfies hs, fun _ hy => output_unique hy (actual_output_satisfies hs)⟩
  · intro s y h
    exact exact_return_and_admission h
  · intro s hs
    obtain ⟨p, hp, hout⟩ := (gluedDomain compact Index).prior hs
    exact ⟨p, (specification_iff_actual_output p _).mpr ⟨hp, hout⟩⟩

/-- The specification is also exactly the common-limit specification of the
existing actual presentations, including renewed admissible input carriage. -/
-- Review role: BRIDGE | ReproductiveSpecificationSymmetry.specification_iff_presentation_limit
theorem specification_iff_presentation_limit {compact : Bool} {Index : Type*}
    [TopologicalSpace (Kernel × State compact Index)] [T2Space (Kernel × State compact Index)]
    (s : State compact Index) (y : Kernel × State compact Index) :
    Specification s y ↔ GluedAdmitted compact Index s ∧
      (presentations compact Index).StableAt atTop s y := by
  rw [specification_iff_actual_output, presentations_realize compact Index s y]

end Drk.FPL.ReproductiveSpecificationSymmetry
