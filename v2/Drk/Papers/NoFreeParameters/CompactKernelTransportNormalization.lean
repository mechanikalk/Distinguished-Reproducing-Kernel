import Drk.Papers.NoFreeParameters.OctonionicCompactPhaseAudit

/-!
Fixed-base normalization of a prescribed complex-line transport law. If the
SAME scalar kernel has K(x,o)=1, the base point o is fixed, and its transport
is K(fx,fy)=a(x) conj(a(y)) K(x,y), the normalized column forces a to be a
constant unit scalar. The pair multiplier is therefore one and transport is
bare kernel invariance. No nonzero multiplier hypothesis is assumed.

Applied to the actual compact cubic kernel, coordinate conjugation cannot
be repaired by arbitrary complex scalar multipliers. This concerns the
specified complex-linear fiber convention. A transport law conjugating the
scalar kernel itself is a different category and is not excluded here.
The fixed-base and prescribed-transport identities remain explicit premises;
no supplier from the complete reproductive datum is claimed by this module.
-/

noncomputable section
namespace Drk.FPL.CompactKernelTransportNormalization

variable {X : Type*}

/-- A normalized multiplier column already determines every weight, including
its nonvanishing and unit norm, without either being a separate premise. -/
-- Review role: BRIDGE | CompactKernelTransportNormalization.constant_unit_of_column
theorem constant_unit_of_column (a : X → ℂ) (o : X)
    (h : ∀ x, a x * star (a o) = 1) :
    (∀ x, a x = a o) ∧ a o * star (a o) = 1 := by
  have hn : star (a o) ≠ 0 := by
    intro hz
    have hh := h o
    rw [hz, mul_zero] at hh
    exact zero_ne_one hh
  exact ⟨fun x => mul_right_cancel₀ hn ((h x).trans (h o).symm), h o⟩

/-- The fixed normalized column of the same transported kernel supplies the
constant-unit conclusion directly. Surjectivity and positivity are unnecessary. -/
-- Review role: MAIN | CompactKernelTransportNormalization.constant_unit_of_weighted_transport
theorem constant_unit_of_weighted_transport (K : X → X → ℂ)
    (a : X → ℂ) (f : X → X) (o : X)
    (hcolumn : ∀ x, K x o = 1) (hfix : f o = o)
    (htransport : ∀ x y, K (f x) (f y) = a x * star (a y) * K x y) :
    (∀ x, a x = a o) ∧ a o * star (a o) = 1 := by
  apply constant_unit_of_column a o
  intro x
  have h := htransport x o
  rw [hfix, hcolumn, hcolumn, mul_one] at h
  exact h.symm

/-- Every prescribed pair multiplier is forced to be exactly one. -/
-- Review role: MAIN | CompactKernelTransportNormalization.multiplier_pair_eq_one
theorem multiplier_pair_eq_one (K : X → X → ℂ)
    (a : X → ℂ) (f : X → X) (o : X)
    (hcolumn : ∀ x, K x o = 1) (hfix : f o = o)
    (htransport : ∀ x y, K (f x) (f y) = a x * star (a y) * K x y)
    (x y : X) : a x * star (a y) = 1 := by
  obtain ⟨hc, hu⟩ := constant_unit_of_weighted_transport K a f o hcolumn hfix htransport
  rw [hc x, hc y]
  exact hu

/-- Prescribed complex-line covariance reduces to exact scalar-kernel
invariance at a fixed normalized base point. -/
-- Review role: MAIN | CompactKernelTransportNormalization.exact_of_weighted_transport
theorem exact_of_weighted_transport (K : X → X → ℂ)
    (a : X → ℂ) (f : X → X) (o : X)
    (hcolumn : ∀ x, K x o = 1) (hfix : f o = o)
    (htransport : ∀ x y, K (f x) (f y) = a x * star (a y) * K x y) :
    ∀ x y, K (f x) (f y) = K x y := by
  intro x y
  rw [htransport, multiplier_pair_eq_one K a f o hcolumn hfix htransport, one_mul]

/-- The convention putting the multiplier on the transported kernel gives
the same conclusion, by its own normalized column. -/
-- Review role: MAIN | CompactKernelTransportNormalization.exact_of_reverse_weighted_transport
theorem exact_of_reverse_weighted_transport (K : X → X → ℂ)
    (a : X → ℂ) (f : X → X) (o : X)
    (hcolumn : ∀ x, K x o = 1) (hfix : f o = o)
    (htransport : ∀ x y, K x y = a x * star (a y) * K (f x) (f y)) :
    ∀ x y, K (f x) (f y) = K x y := by
  have hc : ∀ x, a x * star (a o) = 1 := by
    intro x
    have h := htransport x o
    rw [hfix, hcolumn, hcolumn, mul_one] at h
    exact h.symm
  obtain ⟨ha, hu⟩ := constant_unit_of_column a o hc
  intro x y
  have h := htransport x y
  rw [ha x, ha y, hu, one_mul] at h
  exact h.symm

/-- Inverse multipliers are handled by replacing a(x) with its inverse;
even here no preliminary nonzero-weight assumption is inserted. -/
-- Review role: MAIN | CompactKernelTransportNormalization.exact_of_inverse_weights
theorem exact_of_inverse_weights (K : X → X → ℂ)
    (a : X → ℂ) (f : X → X) (o : X)
    (hcolumn : ∀ x, K x o = 1) (hfix : f o = o)
    (htransport : ∀ x y, K (f x) (f y) = (a x * star (a y))⁻¹ * K x y) :
    ∀ x y, K (f x) (f y) = K x y := by
  apply exact_of_weighted_transport K (fun x => (a x)⁻¹) f o hcolumn hfix
  intro x y
  simpa only [mul_inv, star_inv₀] using htransport x y

/-- Arbitrary complex scalar weights cannot turn coordinate conjugation
into exact complex-linear line transport of the literal compact cubic kernel. -/
-- Review role: MAIN | CompactKernelTransportNormalization.no_weighted_compact_conjugation
theorem no_weighted_compact_conjugation (a : (Fin 2 → ℂ) → ℂ)
    (htransport : ∀ z w : Fin 2 → ℂ,
      KernelJetCarrier.kernel true 3 (fun i => star (z i)) (fun i => star (w i)) =
        a z * star (a w) * KernelJetCarrier.kernel true 3 z w) : False := by
  apply OctonionicCompactPhaseAudit.not_bare_compact_symmetry
  apply exact_of_weighted_transport (KernelJetCarrier.kernel true 3) a
    (fun z i => star (z i)) 0
  · intro z
    simp [KernelJetCarrier.kernel, KernelJetCarrier.overlap]
  · funext i
    simp
  · exact htransport

/-- The inverse-multiplier convention likewise cannot repair that same
compact scalar-kernel defect. Scalar-conjugating transport is not covered. -/
-- Review role: MAIN | CompactKernelTransportNormalization.no_inverse_weighted_compact_conjugation
theorem no_inverse_weighted_compact_conjugation (a : (Fin 2 → ℂ) → ℂ)
    (htransport : ∀ z w : Fin 2 → ℂ,
      KernelJetCarrier.kernel true 3 (fun i => star (z i)) (fun i => star (w i)) =
        (a z * star (a w))⁻¹ * KernelJetCarrier.kernel true 3 z w) : False := by
  apply OctonionicCompactPhaseAudit.not_bare_compact_symmetry
  apply exact_of_inverse_weights (KernelJetCarrier.kernel true 3) a
    (fun z i => star (z i)) 0
  · intro z
    simp [KernelJetCarrier.kernel, KernelJetCarrier.overlap]
  · funext i
    simp
  · exact htransport

end Drk.FPL.CompactKernelTransportNormalization
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
