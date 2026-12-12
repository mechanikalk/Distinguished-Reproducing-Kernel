import Drk.Papers.NoFreeParameters.GeneratedSectionPresentations
import Drk.Papers.DistinguishedReproducingKernel.SpecificationSymmetry

/-!
Symmetry of the full defining equations of the implemented reproductive rule.

The specification is a relation on an input and a candidate whole output. It
does not mention `action`, `successor`, or an assumed output covariance law.
An existential companion is constrained by orthogonality and the carried
frame determinant; the resulting common return computes both kernel fields,
the anchor, the phase and every finite expansion of every indexed section.

We prove preservation of these defining equations under unitary coordinate
transport, then identify the unique solution with the existing actual output.
Exact return, output admission and predecessors complete the recursive rule.
This is the full specified CH2/CP2 construction, not a claim that arbitrary
fields in ClosureProposal or Analytic.Presentations are intrinsically natural.
-/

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

/-- Transform the kernel representative and the complete state together. -/
-- Review role: SUPPORT | ReproductiveSpecificationSymmetry.transportOutput
def transportOutput {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (y : Kernel × State compact Index) :
    Kernel × State compact Index :=
  (fun z w => y.1 (U.conjTranspose.mulVec z) (U.conjTranspose.mulVec w),
    transportState compact Index U y.2)

private theorem state_ext {compact : Bool} {Index : Type*} {s t : State compact Index}
    (hk : s.kernelIn = t.kernelIn) (hp : s.phase = t.phase)
    (hd : s.direction = t.direction) (hc : s.content = t.content) : s = t := by
  cases s
  cases t
  cases hk
  cases hp
  cases hd
  cases hc
  rfl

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

private theorem companion_conditions_transport {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (s : State compact Index) (μ : Vec)
    (ho : (∑ i, star (s.direction i) * μ i) = 0)
    (hdet : (!![s.direction 0, μ 0; s.direction 1, μ 1]).det = s.phase) :
    (∑ i, star ((U.mulVec s.direction) i) * (U.mulVec μ) i) = 0 ∧
    (!![(U.mulVec s.direction) 0, (U.mulVec μ) 0;
      (U.mulVec s.direction) 1, (U.mulVec μ) 1]).det = U.det * s.phase := by
  constructor
  · have hov : overlap (U.mulVec μ) (U.mulVec s.direction) = overlap μ s.direction := by
      simpa only [conjTranspose_conjTranspose, mulVec_mulVec, hU, one_mulVec] using
        overlap_adjoint U.conjTranspose μ (U.mulVec s.direction)
    simpa [overlap, mul_comm] using hov.trans (by simpa [overlap, mul_comm] using ho)
  · have he : (!![(U.mulVec s.direction) 0, (U.mulVec μ) 0;
        (U.mulVec s.direction) 1, (U.mulVec μ) 1]) =
        U * (!![s.direction 0, μ 0; s.direction 1, μ 1]) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [he, Matrix.det_mul, hdet]

/-- Every defining equation is preserved. The proof transports the companion
witness and expands the same section pullback; it does not use successor
covariance or covariance of the existing presentation values. -/
-- Review role: MAIN | ReproductiveSpecificationSymmetry.specification_transport
theorem specification_transport {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} {y : Kernel × State compact Index}
    (h : Specification s y) :
    Specification (transportState compact Index U s) (transportOutput U y) := by
  rcases h with ⟨hs, μ, ho, hdet, hk, hi, hp, hd, hc⟩
  have hframe := companion_conditions_transport U hU s μ ho hdet
  let Q := tangentGenerator s.direction μ
  let Q' := tangentGenerator (U.mulVec s.direction) (U.mulVec μ)
  have hq : Q' = U * Q * U.conjTranspose :=
    IntrinsicGeneratorRecursion.tangentGenerator_covariance U hU _ _
  have hleft : U.conjTranspose * Q' = Q * U.conjTranspose := by
    rw [hq]
    calc
      _ = (U.conjTranspose * U) * Q * U.conjTranspose := by noncomm_ring
      _ = Q * U.conjTranspose := by rw [hU, one_mul]
  have hright : Q' * U = U * Q := by
    rw [hq]
    calc
      _ = U * Q * (U.conjTranspose * U) := by noncomm_ring
      _ = U * Q := by rw [hU, mul_one]
  refine ⟨transportState_admitted compact Index U hU hs, U.mulVec μ,
    hframe.1, hframe.2, ?_, ?_, ?_, ?_, ?_⟩
  · funext z w
    change y.1 (U.conjTranspose.mulVec z) (U.conjTranspose.mulVec w) =
      s.kernelIn (U.conjTranspose.mulVec (Q'.mulVec z))
        (U.conjTranspose.mulVec (Q'.mulVec w))
    rw [hk]
    simp only [mulVec_mulVec, hleft, Q]
  · change (fun z w => y.2.kernelIn (U.conjTranspose.mulVec z)
        (U.conjTranspose.mulVec w)) = _
    rw [hi]
    rfl
  · change U.det * y.2.phase = U.det * s.phase
    rw [hp]
  · change U.mulVec y.2.direction = Q'.mulVec (U.mulVec s.direction)
    rw [hd]
    simp only [mulVec_mulVec, hright, Q]
  · intro i p
    rw [transported_expansion]
    obtain ⟨p₀⟩ := expansion_nonempty compact (s.content i)
    have hci := hc i p₀
    rw [transported_expansion] at hci
    funext z
    change (y.2.content i : Section) (U.conjTranspose.mulVec z) =
      (s.content i : Section) (U.conjTranspose.mulVec (Q'.conjTranspose.mulVec z))
    rw [hci]
    change (s.content i : Section) (Q.conjTranspose.mulVec (U.conjTranspose.mulVec z)) = _
    have ha : Q.conjTranspose * U.conjTranspose = U.conjTranspose * Q'.conjTranspose := by
      simpa only [conjTranspose_mul] using (congrArg Matrix.conjTranspose hright).symm
    simp only [mulVec_mulVec, ha]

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

/-- Symmetry of the unique output is obtained from symmetry of its defining
conditions. The prior whole-state covariance theorem is not used. -/
-- Review role: MAIN | ReproductiveSpecificationSymmetry.successor_covariant_of_specification
theorem successor_covariant_of_specification {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    (gluedProposal compact Index).successor (transportState compact Index U s) =
      transportState compact Index U ((gluedProposal compact Index).successor s) := by
  have hleft := actual_output_satisfies (transportState_admitted compact Index U hU hs)
  have he := DRK.SpecificationSymmetry.unique_output_transport Specification
    (transportState compact Index U) (transportOutput U)
    (actual_output_satisfies hs) hleft (fun hx hy => output_unique hx hy)
    (fun hy => specification_transport U hU hy)
  exact congrArg Prod.snd he

/-- A symmetry fixing the complete input fixes its uniquely specified whole
output. The kernel component is transported as well as the whole state. -/
-- Review role: MAIN | ReproductiveSpecificationSymmetry.output_fixed_of_specification
theorem output_fixed_of_specification {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} {y : Kernel × State compact Index}
    (h : Specification s y) (hfix : transportState compact Index U s = s) :
    transportOutput U y = y :=
  DRK.SpecificationSymmetry.relation_output_fixed Specification
    (fun hx hy => output_unique hx hy) (transportState compact Index U) (transportOutput U)
    (fun hy => specification_transport U hU hy) hfix h

/-- The same derived covariance holds at every event of the recursive branch. -/
-- Review role: BRIDGE | ReproductiveSpecificationSymmetry.history_covariant_of_specification
theorem history_covariant_of_specification {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (r : ℕ) :
    ((gluedProposal compact Index).successor^[r]) (transportState compact Index U s) =
      transportState compact Index U (((gluedProposal compact Index).successor^[r]) s) :=
  RecursivePhaseWitness.successor_iterate_covariance
    (gluedProposal compact Index) (gluedDomain compact Index) (glued_branch compact Index)
    (transportState compact Index U)
    (fun _ ht => successor_covariant_of_specification U hU ht) hs r

/-- The actual allowed finite evaluations solve the independently stated
specification. All input expansions and all indexed sections are retained. -/
-- Review role: BRIDGE | ReproductiveSpecificationSymmetry.presentation_satisfies_specification
theorem presentation_satisfies_specification {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) (p : Presentation s) :
    Specification s (value s p) := by
  rw [value_eq_actual_output]
  exact actual_output_satisfies hs

/-- Evaluated naturality follows from the primitive specification calculation
and uniqueness. Neither the previous value-covariance theorem nor an action
covariance premise is used. -/
-- Review role: BRIDGE | ReproductiveSpecificationSymmetry.presentation_values_transport
theorem presentation_values_transport {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (p : Presentation s) (q : Presentation (transportState compact Index U s)) :
    value _ q = transportOutput U (value s p) := by
  exact output_unique
    (presentation_satisfies_specification (transportState_admitted compact Index U hU hs) q)
    (specification_transport U hU (presentation_satisfies_specification hs p))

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
