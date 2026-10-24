import Drk.Papers.NoFreeParameters.IntrinsicPhaseSuccessor
import Drk.Papers.NoFreeParameters.ActualSuccessorCovariance
import Drk.Papers.DistinguishedReproducingKernel.Analytic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Finite presentations of every indexed section in the constructed state.
Their evaluations equal the full actual output and transport covariantly.
Allowed presentations constrain the input expansion, not its output. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.GeneratedSectionPresentations

open Matrix Filter Topology GlobalReturnSuccessor IntrinsicPhaseSuccessor
open KernelJetCarrier KernelSectionTransport ActualSuccessorCovariance

/-- All finite expansions of one carried section; only the input is constrained. -/
-- Review role: SUPPORT | GeneratedSectionPresentations.Expansion
def Expansion (compact : Bool) (f : sectionSpan compact) :=
  {c : Vec →₀ ℂ // Finsupp.linearCombination ℂ (kernelSection compact 3) c = (f : Section)}

/-- Span membership supplies an expansion without a new content hypothesis. -/
-- Review role: BRIDGE | GeneratedSectionPresentations.expansion_nonempty
theorem expansion_nonempty (compact : Bool) (f : sectionSpan compact) :
    Nonempty (Expansion compact f) := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp f.property
  exact ⟨⟨c, hc⟩⟩

/-- Expand every indexed component, retaining the complete state. -/
-- Review role: SUPPORT | GeneratedSectionPresentations.Presentation
def Presentation {compact : Bool} {Index : Type*} (s : State compact Index) :=
  (i : Index) → Expansion compact (s.content i)

private theorem presentation_nonempty {compact : Bool} {Index : Type*}
    (s : State compact Index) : Nonempty (Presentation s) := by
  classical
  exact ⟨fun i => Classical.choice (expansion_nonempty compact (s.content i))⟩

/-- Evaluating the moved labels is exactly the common section pullback. -/
-- Review role: BRIDGE | GeneratedSectionPresentations.transported_expansion
theorem transported_expansion (compact : Bool) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (f : sectionSpan compact) (p : Expansion compact f) :
    Finsupp.linearCombination ℂ (fun w => kernelSection compact 3 (U.mulVec w)) p.val =
      pullback U (f : Section) := by
  have he : (fun w => kernelSection compact 3 (U.mulVec w)) =
      (fun w => pullback U (kernelSection compact 3 w)) := by
    funext w
    exact (pullback_section compact 3 U w).symm
  rw [he]
  exact ((pullback U).map_finsupp_linearCombination p.val).symm.trans
    (congrArg (pullback U) p.property)

/-- Reconstruct the produced section from the coefficients and transported labels. -/
-- Review role: SUPPORT | GeneratedSectionPresentations.producedSection
def producedSection {compact : Bool} {Index : Type*} (s : State compact Index)
    (p : Presentation s) (i : Index) : sectionSpan compact :=
  ⟨Finsupp.linearCombination ℂ
    (fun w => kernelSection compact 3 ((stateGenerator s).mulVec w)) (p i).val,
    by
      rw [transported_expansion compact (stateGenerator s) (s.content i) (p i)]
      exact (sectionTransport compact (stateGenerator s) (s.content i)).property⟩

/-- The kernel, determinant, anchor, and every section use the same state-derived return. -/
-- Review role: SUPPORT | GeneratedSectionPresentations.value
def value {compact : Bool} {Index : Type*} (s : State compact Index)
    (p : Presentation s) : Kernel × State compact Index :=
  (gluedKernel compact Index s,
    { kernelIn := gluedKernel compact Index s
      phase := s.phase
      direction := (stateGenerator s).mulVec s.direction
      content := producedSection s p })

/-- Independence of the input expansions is proved by section linearity. -/
-- Review role: BRIDGE | GeneratedSectionPresentations.value_eq_actual_output
theorem value_eq_actual_output {compact : Bool} {Index : Type*}
    (s : State compact Index) (p : Presentation s) :
    value s p = (gluedKernel compact Index s, (gluedProposal compact Index).successor s) := by
  have hc : producedSection s p = fun i =>
      sectionTransport compact (stateGenerator s) (s.content i) := by
    funext i
    apply Subtype.ext
    exact transported_expansion compact (stateGenerator s) (s.content i) (p i)
  simp only [value, hc, glued_actual_successor, gluedStep, step]
  rfl

/-- Exact finite evaluations, regarded as a constant approximation sequence.
The stages are not a physical-time parameter. -/
-- Review role: SUPPORT | GeneratedSectionPresentations.presentations
def presentations (compact : Bool) (Index : Type*) :
    DRK.Analytic.Presentations (State compact Index) (Kernel × State compact Index) ℕ where
  presentation := Presentation
  nonempty := presentation_nonempty
  value := fun s p _ => value s p

/-- The calculated finite evaluations converge to the same actual whole output. -/
-- Review role: BRIDGE | GeneratedSectionPresentations.presentations_realize
theorem presentations_realize (compact : Bool) (Index : Type*)
    [TopologicalSpace (Kernel × State compact Index)] [T2Space (Kernel × State compact Index)] :
    DRK.Analytic.Realizes (presentations compact Index) atTop (gluedProposal compact Index) := by
  intro s output
  have hval (p : Presentation s) :
      (presentations compact Index).value s p =
        fun _ => (gluedKernel compact Index s, (gluedProposal compact Index).successor s) := by
    funext j
    exact value_eq_actual_output s p
  constructor
  · intro h p
    have hout : (gluedKernel compact Index s, (gluedProposal compact Index).successor s) =
        output := Option.some.inj h
    rw [hval p, hout]
    exact tendsto_const_nhds
  · intro h
    obtain ⟨p⟩ := presentation_nonempty s
    have hp := h p
    rw [hval p] at hp
    have heq := tendsto_nhds_unique tendsto_const_nhds hp
    exact congrArg some heq

/-- Covariance of evaluated presentations is derived from the calculated
full successor and applies to ANY input expansions at the two presentations. -/
-- Review role: BRIDGE | GeneratedSectionPresentations.value_covariant
theorem value_covariant {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (p : Presentation s) (q : Presentation (transportState compact Index U s)) :
    (value _ q).2 = transportState compact Index U (value s p).2 := by
  simp only [value_eq_actual_output]
  exact glued_successor_covariance compact Index U hU hs

end Drk.FPL.GeneratedSectionPresentations
