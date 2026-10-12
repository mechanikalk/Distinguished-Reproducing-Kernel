import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
A continuous connected family of real-linear transports cannot switch between
complex-linear and conjugate-linear scalar laws. This is a downstream tool
for scalar laws calculated from an evaluation family, not an assumption that
every real transport is semilinear. Continuity concerns the actual transport
of vectors; it is not inferred from pointwise existence of presentation limits.
-/

noncomputable section
namespace Drk.FPL.ConnectedScalarTransport

variable {V T : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V]
    [TopologicalSpace T] [PreconnectedSpace T] [Nontrivial V]

omit [NormedSpace ℝ V] [Nontrivial V] in
private theorem double_ne_zero {v : V} (hv : v ≠ 0) : v + v ≠ 0 := by
  rw [← two_smul ℂ]
  exact smul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hv

/-- The scalar-transport category stays complex-linear along a connected
continuous family once it is complex-linear at one member. -/
-- Review role: MAIN | ConnectedScalarTransport.linear_of_connected
theorem linear_of_connected (A : T → V ≃ₗ[ℝ] V)
    (hcontinuous : ∀ v : V, Continuous (fun t => A t v))
    (hscalar : ∀ t, (∀ a : ℂ, ∀ v, A t (a • v) = a • A t v) ∨
      (∀ a : ℂ, ∀ v, A t (a • v) = star a • A t v))
    (t₀ : T) (hzero : ∀ a : ℂ, ∀ v, A t₀ (a • v) = a • A t₀ v) :
    ∀ t, ∀ a : ℂ, ∀ v, A t (a • v) = a • A t v := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f : T → ℝ := fun t => ‖A t (Complex.I • v) - Complex.I • A t v‖
  let g : T → ℝ := fun t => ‖A t (Complex.I • v) + Complex.I • A t v‖
  have hiv (t : T) : Complex.I • A t v ≠ 0 :=
    smul_ne_zero Complex.I_ne_zero (by
      intro h
      apply hv
      apply (A t).injective
      simpa using h)
  have hlin (t : T) (h : ∀ a : ℂ, ∀ w, A t (a • w) = a • A t w) :
      f t = 0 ∧ g t ≠ 0 := by
    constructor
    · simp [f, h]
    · change ‖A t (Complex.I • v) + Complex.I • A t v‖ ≠ 0
      rw [h]
      exact norm_ne_zero_iff.mpr (double_ne_zero (hiv t))
  have hanti (t : T) (h : ∀ a : ℂ, ∀ w, A t (a • w) = star a • A t w) :
      f t ≠ 0 ∧ g t = 0 := by
    have hh : A t (Complex.I • v) = -(Complex.I • A t v) := by
      rw [h]
      simp
    constructor
    · change ‖A t (Complex.I • v) - Complex.I • A t v‖ ≠ 0
      rw [hh, sub_eq_add_neg, ← neg_add, norm_neg]
      exact norm_ne_zero_iff.mpr (double_ne_zero (hiv t))
    · simp [g, hh]
  have hden (t : T) : f t + g t ≠ 0 := by
    rcases hscalar t with h | h
    · obtain ⟨hf, hg⟩ := hlin t h
      simpa [hf] using hg
    · obtain ⟨hf, hg⟩ := hanti t h
      simpa [hg] using hf
  let ratio : T → ℝ := fun t => f t / (f t + g t)
  have hr : Continuous ratio := by
    have hf : Continuous f :=
      ((hcontinuous (Complex.I • v)).sub (continuous_const.smul (hcontinuous v))).norm
    have hg : Continuous g :=
      ((hcontinuous (Complex.I • v)).add (continuous_const.smul (hcontinuous v))).norm
    exact hf.div (hf.add hg) hden
  have hvalues : Set.MapsTo ratio Set.univ ({0, 1} : Set ℝ) := by
    intro t _
    rcases hscalar t with h | h
    · obtain ⟨hf, _⟩ := hlin t h
      simp [ratio, hf]
    · obtain ⟨hf, hg⟩ := hanti t h
      simp [ratio, hg, hf]
  have hconstant (t : T) : ratio t = ratio t₀ :=
    isPreconnected_univ.constant_of_mapsTo ((Set.finite_singleton (1 : ℝ)).insert 0).isDiscrete
      hr.continuousOn hvalues (Set.mem_univ t) (Set.mem_univ t₀)
  intro t
  rcases hscalar t with h | h
  · exact h
  · obtain ⟨hf, hg⟩ := hanti t h
    have hz := (hlin t₀ hzero).1
    have he := hconstant t
    norm_num [ratio, hf, hg, hz] at he

end Drk.FPL.ConnectedScalarTransport
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
