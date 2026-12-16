import Drk.Papers.NoFreeParameters.CompactCubicSections
import Drk.Papers.NoFreeParameters.GlobalReturnSuccessor

noncomputable section
open Drk.FPL CompactCubicSections

-- The ten coefficient pairs are distinct and have total degree at most
-- three; lower-degree monomials are retained as required by homogenization.
example :
    (∀ i : Fin 10, firstDegree i + secondDegree i ≤ 3) ∧
    Function.Injective (fun i : Fin 10 => (firstDegree i, secondDegree i)) := by
  decide

-- The actual compact kernel, not an independently chosen polynomial,
-- produces the declared ten coefficients and multinomial weights.
example (z w : CompactCubicSections.Vec) :
    KernelJetCarrier.kernel true 3 z w =
      ∑ i : Fin 10, (weights i * star (monomial i w)) * monomial i z := by
  have h := congrFun (kernelSection_eq_synthesis w) z
  exact h

-- The established whole compact sectionSpan has dimension ten by equality
-- with the constructed carrier; no ten-dimensional ambient space is supplied.
example : Module.finrank ℂ (GlobalReturnSuccessor.sectionSpan true) = 10 := by
  change Module.finrank ℂ
    (Submodule.span ℂ (Set.range
      (KernelJetCarrier.kernelSection true 3 : CompactCubicSections.Vec →
        (CompactCubicSections.Vec → ℂ)))) = 10
  rw [kernel_sections_span_eq]
  exact sectionSpace_finrank

-- Its pointwise closure adds no new sections.
example : IsClosed ((GlobalReturnSuccessor.sectionSpan true) :
    Set (CompactCubicSections.Vec → ℂ)) := by
  change IsClosed ((Submodule.span ℂ (Set.range
    (KernelJetCarrier.kernelSection true 3 : CompactCubicSections.Vec →
      (CompactCubicSections.Vec → ℂ)))) : Set (CompactCubicSections.Vec → ℂ))
  rw [kernel_sections_span_eq]
  exact sectionSpace_closed

-- Interior labels generate exactly the same complete compact carrier as
-- arbitrary chart labels; this is stronger than selecting a convenient slice.
example :
    Submodule.span ℂ (Set.range (fun w : {w : CompactCubicSections.Vec //
      ∑ j, Complex.normSq (w j) < 1} => KernelJetCarrier.kernelSection true 3 w.val)) =
      GlobalReturnSuccessor.sectionSpan true := by
  exact interior_sections_span_eq.trans kernel_sections_span_eq.symm

-- Functional equality determines every one of the ten coefficients.
example (c : Fin 10 → ℂ) (h : synthesis c = 0) : c = 0 := by
  apply synthesis_injective
  simpa using h

#print axioms synthesis_apply
#print axioms synthesis_injective
#print axioms coordinateEquiv_apply
#print axioms sectionSpace_finrank
#print axioms sectionSpace_closed
#print axioms kernelSection_eq_synthesis
#print axioms probes_inside_ball
#print axioms probe_sections_span_eq
#print axioms kernel_sections_span_eq
#print axioms interior_sections_span_eq
