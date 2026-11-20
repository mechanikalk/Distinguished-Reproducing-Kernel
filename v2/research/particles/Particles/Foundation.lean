import HilbertPolya.NativeRadialSymbol
import HilbertPolya.CompactReturnSpectrum
import Drk.Papers.NoFreeParameters.CompactHomogeneousReturn
import Drk.Papers.NoFreeParameters.QuadraticCommutatorSelection

/-!
Frozen upstream results, exposed under a particle-paper namespace. These are
results about the specified kernels and their carriers, not a derivation of
particle representations, masses or generations. The homogeneous carrier,
section space and radial-symbol space are deliberately different types.
-/
noncomputable section
namespace Particles.Foundation

abbrev HomogeneousCarrier := Fin 3 → ℂ
abbrev TangentCarrier := Fin 2 → ℂ
abbrev CompactSections := Drk.FPL.CompactCubicSections.sectionSpace
abbrev RadialSymbols := Fin 4 → ℂ

theorem carrier_dimensions :
    Module.finrank ℂ HomogeneousCarrier = 3 ∧
    Module.finrank ℂ TangentCarrier = 2 ∧
    Module.finrank ℂ CompactSections = 10 ∧
    Module.finrank ℂ RadialSymbols = 4 := by
  refine ⟨by simp [HomogeneousCarrier], by simp [TangentCarrier],
    Drk.FPL.CompactCubicSections.sectionSpace_finrank, by simp [RadialSymbols]⟩

theorem compact_section_return_four (f : CompactSections) :
    (HilbertPolya.CompactReturnSpectrum.sectionQuarter^[4]) f = f := by
  simpa [Function.iterate_succ_apply'] using
    HilbertPolya.CompactReturnSpectrum.sectionQuarter_four f

theorem radial_response_quadratic :
    (4 : ℂ) • (HilbertPolya.NativeRadialSymbol.compactRate *
      HilbertPolya.NativeRadialSymbol.compactRate) - 1 =
      HilbertPolya.NativeRadialSymbol.radialMatrix :=
  HilbertPolya.NativeRadialSymbol.compactRate_square

/-- The stronger upstream quadratic argument removes trace balance from the
upper bound. This does not identify arbitrary DRK data with a single pair. -/
theorem dimension_bound_of_pair {n : Type*} [Fintype n] [DecidableEq n]
    (u v : n → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hq : Drk.FPL.CommutatorSelection.tangentGenerator u v *
      Drk.FPL.CommutatorSelection.tangentGenerator u v = c • 1) :
    Fintype.card n ≤ 2 := by
  have hd := Drk.FPL.QuadraticCommutatorSelection.det_ne_zero_of_shifted_quadratic
    (Drk.FPL.CommutatorSelection.pairBlock u v) c hc hq
  have hspan : Submodule.span ℂ (Set.range ![u, v]) = ⊤ := by
    apply top_unique
    intro x _
    have hx : (Drk.FPL.CommutatorSelection.pairBlock u v).mulVec
        ((Drk.FPL.CommutatorSelection.pairBlock u v)⁻¹.mulVec x) = x := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
        Matrix.one_mulVec]
    rw [← hx]
    exact Drk.FPL.CommutatorSelection.pairBlock_image_mem u v _
  have hdim := finrank_range_le_card (R := ℂ) ![u, v]
  change Module.finrank ℂ (Submodule.span ℂ (Set.range ![u, v])) ≤ 2 at hdim
  rw [hspan] at hdim
  simpa using hdim

/-- Historical name retained, with the redundant trace hypothesis eliminated. -/
theorem dimension_bound_of_balanced_pair {n : Type*} [Fintype n] [DecidableEq n]
    (u v : n → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hq : Drk.FPL.CommutatorSelection.tangentGenerator u v *
      Drk.FPL.CommutatorSelection.tangentGenerator u v = c • 1) :
    Fintype.card n ≤ 2 := dimension_bound_of_pair u v c hc hq

end Particles.Foundation
