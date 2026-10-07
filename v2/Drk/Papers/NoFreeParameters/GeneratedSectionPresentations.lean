import Drk.Papers.NoFreeParameters.RecursivePhaseWitness
import Drk.Papers.NoFreeParameters.ActualSuccessorCovariance
import Drk.Papers.DistinguishedReproducingKernel.Analytic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
Finite section presentations of the existing complete reproductive construction.

Each allowed presentation expands EVERY indexed input section in the same
canonical kernel sections. Evaluation transports the labels with the generator
reconstructed from that input's carried frame, keeping the coefficients. We
prove that all such expansions give the actual whole-state output. No output
equality is included in the definition of an allowed presentation.

These are exact finite presentations of algebraic section content. They do not
assert that every abstract DRK realization must use this label-transport rule.
In particular `sharedReturn` remains the specified construction, not a result
of the abstract `Analytic.Realizes` predicate.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.GeneratedSectionPresentations

open Matrix Filter Topology GlobalReturnSuccessor IntrinsicPhaseSuccessor
open KernelJetCarrier KernelSectionTransport RecursivePhaseWitness
open ActualSuccessorCovariance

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

/-- Renewal of admission supplies another input expansion at EVERY actual event. -/
-- Review role: BRIDGE | GeneratedSectionPresentations.recursive_value_exact
theorem recursive_value_exact (compact : Bool) (δ : ℂ) (hδ : ‖δ‖ = 1)
    (m : ℕ)
    (p : Presentation (((gluedProposal compact Unit).successor^[m]) (phaseSeed compact δ))) :
    value _ p = (kernel compact 3,
      ((gluedProposal compact Unit).successor^[m + 1]) (phaseSeed compact δ)) := by
  rw [value_eq_actual_output]
  have h := section_orbit_exact_output compact δ hδ m
  exact Option.some.inj h

/-- Any two allowed expansions give the previously calculated nonzero witness;
no assumption on presentation limits or mixing occurs here. -/
-- Review role: BRIDGE | GeneratedSectionPresentations.presentation_witness
theorem presentation_witness (compact : Bool)
    (p : Presentation (phaseSeed compact (-1))) (q : Presentation (phaseSeed compact 1)) :
    (((value _ p).2.content () : Section) ![0, (1 / 2 : ℂ)] *
        ((value _ q).2.content () : Section) 0 -
      ((value _ q).2.content () : Section) ![0, (1 / 2 : ℂ)] *
        ((value _ p).2.content () : Section) 0) =
      if compact then (49 / 32 : ℂ) else (6272 / 3375 : ℂ) := by
  simp only [value_eq_actual_output]
  exact one_event_phase_witness compact

/-- Unitary presentation transport moves every expansion label and leaves
its coefficient attached to that label; allowedness is proved on the input. -/
-- Review role: BRIDGE | GeneratedSectionPresentations.transportExpansion
def transportExpansion (compact : Bool) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (f : sectionSpan compact) (p : Expansion compact f) :
    Expansion compact (sectionTransport compact U f) :=
  ⟨p.val.mapDomain U.mulVec, by
    rw [Finsupp.linearCombination_mapDomain]
    exact transported_expansion compact U f p⟩

/-- The same label transport gives an allowed expansion of the complete moved state. -/
-- Review role: SUPPORT | GeneratedSectionPresentations.transportPresentation
def transportPresentation {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (s : State compact Index) (p : Presentation s) :
    Presentation (transportState compact Index U s) :=
  fun i => transportExpansion compact U (s.content i) (p i)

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

/-- The transported expansion is allowed independently of limit agreement;
the section covariance then holds at EVERY approximation stage. -/
-- Review role: BRIDGE | GeneratedSectionPresentations.presentation_covariant
theorem presentation_covariant {compact : Bool} {Index : Type*}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    {s : State compact Index} (hs : GluedAdmitted compact Index s)
    (p : Presentation s) (i : Index) (j : ℕ) (z : Vec) :
    (((presentations compact Index).value (transportState compact Index U s)
      (transportPresentation U s p) j).2.content i : Section) z =
      (((presentations compact Index).value s p j).2.content i : Section)
        (U.conjTranspose.mulVec z) := by
  exact congrArg (fun t : State compact Index => (t.content i : Section) z)
    (value_covariant U hU hs p (transportPresentation U s p))

/-- The phase-family presentation comparison has no supplied hcalc: its
covariance follows from transport of all input fields and the same successor. -/
-- Review role: BRIDGE | GeneratedSectionPresentations.phase_presentation_covariant
theorem phase_presentation_covariant (compact : Bool)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (hfix : U.mulVec (![1, 0] : Vec) = ![1, 0])
    (δ : ℂ) (hδ : ‖δ‖ = 1)
    (p : Presentation (phaseSeed compact δ))
    (q : Presentation (phaseSeed compact (U.det * δ))) (j : ℕ) (z : Vec) :
    (((presentations compact Unit).value (phaseSeed compact (U.det * δ)) q j).2.content ()
      : Section) z =
      (((presentations compact Unit).value (phaseSeed compact δ) p j).2.content () : Section)
        (U.conjTranspose.mulVec z) := by
  change ((value _ q).2.content () : Section) z =
    ((value _ p).2.content () : Section) (U.conjTranspose.mulVec z)
  simp only [value_eq_actual_output]
  exact producedAfter_covariant compact 1 U hU hfix δ hδ z

/-- A nonzero witness is calculated for any allowed expansions of the two
phase inputs, with the complete returned state retained. -/
-- Review role: BRIDGE | GeneratedSectionPresentations.presentation_witness_ne_zero
theorem presentation_witness_ne_zero (compact : Bool)
    (p : Presentation (phaseSeed compact (-1))) (q : Presentation (phaseSeed compact 1)) :
    (((value _ p).2.content () : Section) ![0, (1 / 2 : ℂ)] *
        ((value _ q).2.content () : Section) 0 -
      ((value _ q).2.content () : Section) ![0, (1 / 2 : ℂ)] *
        ((value _ p).2.content () : Section) 0) ≠ 0 := by
  rw [presentation_witness]
  cases compact <;> norm_num

end Drk.FPL.GeneratedSectionPresentations
