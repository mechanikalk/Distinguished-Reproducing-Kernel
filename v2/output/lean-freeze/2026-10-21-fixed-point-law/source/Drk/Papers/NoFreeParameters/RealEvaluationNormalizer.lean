import Drk.Papers.NoFreeParameters.CompactCubicEvaluationCommutant
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic

/-!
A real normalizer of a complex evaluation-energy family transports its complex
structure into the family's real commutant. If that commutant is exactly the
complex scalars, the normalizer is complex linear or conjugate linear. The
normalization law includes an onto label action and arbitrary nonzero REAL
weights; neither complex linearity nor a scalar transport law is presumed.

The actual compact cubic evaluation commutant supplies the algebraic premise
in the downstream specialization. Normalizing the local energy family is
stronger than preserving the global Hilbert norm or the tangent determinant;
those global identities are not asserted to supply it automatically.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.RealEvaluationNormalizer

variable {V X : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V]

/-- The scalar complex structure conjugated by a merely real transport. -/
-- Review role: SUPPORT | RealEvaluationNormalizer.conjugateI
def conjugateI (U : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  U.toLinearMap.comp
    (((Complex.I • (LinearMap.id : V →ₗ[ℂ] V)).restrictScalars ℝ).comp
      U.symm.toLinearMap)

private theorem conjugateI_apply (U : V ≃ₗ[ℝ] V) (v : V) :
    conjugateI U v = U (Complex.I • U.symm v) := rfl

/-- Transporting the whole energy family preserves its commutant. The real
weight cancels only because it is nonzero, and surjectivity covers every
label in the target family. -/
-- Review role: BRIDGE | RealEvaluationNormalizer.conjugateI_commutes
theorem conjugateI_commutes (G : X → V →ₗ[ℂ] V) (U : V ≃ₗ[ℝ] V)
    (e : X → X) (he : Function.Surjective e) (a : X → ℝ)
    (ha : ∀ x, a x ≠ 0)
    (htransport : ∀ x v, U (G x v) = a x • G (e x) (U v)) :
    ∀ x v, conjugateI U (G x v) = G x (conjugateI U v) := by
  intro y v
  obtain ⟨x, rfl⟩ := he y
  apply smul_right_injective V (ha x)
  calc
    a x • conjugateI U (G (e x) v) =
        conjugateI U (a x • G (e x) v) := (map_smul (conjugateI U) (a x) _).symm
    _ = conjugateI U (U (G x (U.symm v))) := by
      rw [htransport, U.apply_symm_apply]
    _ = U (Complex.I • G x (U.symm v)) := by
      rw [conjugateI_apply, U.symm_apply_apply]
    _ = U (G x (Complex.I • U.symm v)) := by rw [(G x).map_smul]
    _ = a x • G (e x) (conjugateI U v) := by
      rw [conjugateI_apply]
      exact htransport x _

/-- Conjugation preserves the square of the SAME scalar complex structure. -/
-- Review role: BRIDGE | RealEvaluationNormalizer.conjugateI_square
theorem conjugateI_square (U : V ≃ₗ[ℝ] V) (v : V) :
    conjugateI U (conjugateI U v) = -v := by
  simp only [conjugateI_apply, U.symm_apply_apply, smul_smul,
    Complex.I_mul_I, neg_one_smul, map_neg, U.apply_symm_apply]

/-- Once the transported complex structure lies in the calculated scalar
commutant, its square leaves exactly the two orientations of that structure. -/
-- Review role: MAIN | RealEvaluationNormalizer.conjugateI_eq_or_neg
theorem conjugateI_eq_or_neg [Nontrivial V]
    (G : X → V →ₗ[ℂ] V)
    (hcommutant : ∀ T : V →ₗ[ℝ] V,
      (∀ x v, T (G x v) = G x (T v)) → ∃ c : ℂ, ∀ v, T v = c • v)
    (U : V ≃ₗ[ℝ] V) (e : X → X) (he : Function.Surjective e)
    (a : X → ℝ) (ha : ∀ x, a x ≠ 0)
    (htransport : ∀ x v, U (G x v) = a x • G (e x) (U v)) :
    (∀ v, U (Complex.I • v) = Complex.I • U v) ∨
      (∀ v, U (Complex.I • v) = (-Complex.I) • U v) := by
  obtain ⟨c, hc⟩ := hcommutant (conjugateI U)
    (conjugateI_commutes G U e he a ha htransport)
  have hsq : c * c = -1 := by
    apply eq_of_smul_eq_smul (α := V)
    intro v
    calc
      (c * c) • v = conjugateI U (conjugateI U v) := by rw [hc, hc, smul_smul]
      _ = (-1 : ℂ) • v := by rw [conjugateI_square, neg_one_smul]
  have hcI : c = Complex.I ∨ c = -Complex.I :=
    eq_or_eq_neg_of_sq_eq_sq c Complex.I (by simpa only [pow_two, Complex.I_mul_I] using hsq)
  rcases hcI with rfl | rfl
  · left
    intro v
    simpa only [conjugateI_apply, U.symm_apply_apply] using hc (U v)
  · right
    intro v
    simpa only [conjugateI_apply, U.symm_apply_apply] using hc (U v)

private theorem coe_smul (r : ℝ) (v : V) : (r : ℂ) • v = r • v :=
  IsScalarTower.algebraMap_smul ℂ r v

private theorem map_smul_decomposition (U : V ≃ₗ[ℝ] V) (c : ℂ) (v : V) :
    U (c • v) = c.re • U v + c.im • U (Complex.I • v) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, coe_smul, coe_smul,
    map_add, map_smul, map_smul]

/-- The complex-versus-conjugate category is derived uniformly on the entire
carrier. It is not a separately chosen category for each vector or label. -/
-- Review role: MAIN | RealEvaluationNormalizer.complex_or_conjugate
theorem complex_or_conjugate [Nontrivial V]
    (G : X → V →ₗ[ℂ] V)
    (hcommutant : ∀ T : V →ₗ[ℝ] V,
      (∀ x v, T (G x v) = G x (T v)) → ∃ c : ℂ, ∀ v, T v = c • v)
    (U : V ≃ₗ[ℝ] V) (e : X → X) (he : Function.Surjective e)
    (a : X → ℝ) (ha : ∀ x, a x ≠ 0)
    (htransport : ∀ x v, U (G x v) = a x • G (e x) (U v)) :
    (∀ c : ℂ, ∀ v, U (c • v) = c • U v) ∨
      (∀ c : ℂ, ∀ v, U (c • v) = star c • U v) := by
  rcases conjugateI_eq_or_neg G hcommutant U e he a ha htransport with hp | hm
  · left
    intro c v
    rw [map_smul_decomposition, hp, ← coe_smul c.re,
      ← coe_smul c.im, smul_smul, ← add_smul, Complex.re_add_im]
  · right
    intro c v
    rw [map_smul_decomposition, hm, ← coe_smul c.re,
      ← coe_smul c.im, smul_smul, ← add_smul]
    congr 1
    apply Complex.ext <;> simp

section ActualCompact

open CompactCubicSections CompactCubicEvaluationCommutant CompactCubicKernelLift

/-- The existing lift of an exact scalar-kernel label symmetry supplies the
energy transport law itself, on every section of the complete carrier. -/
-- Review role: BRIDGE | RealEvaluationNormalizer.actual_kernel_lift_energy
theorem actual_kernel_lift_energy (e : Vec ≃ Vec) (hK : PreservesKernel e)
    (z : Vec) (f : sectionSpace) :
    lift e hK (energy z f) = energy (e z) (lift e hK f) := by
  change lift e hK ((f : Vec → ℂ) z • kernelVector z) =
    (lift e hK f : Vec → ℂ) (e z) • kernelVector (e z)
  rw [map_smul, lift_section, lift_apply, e.symm_apply_apply]

/-- On the complete actual compact cubic section carrier, the commutant
premise is supplied by the evaluated kernel calculation. Only normalization
of that same local family, including coverage and nonzero real weights,
remains an explicit transport requirement. -/
-- Review role: MAIN | RealEvaluationNormalizer.actual_complex_or_conjugate
theorem actual_complex_or_conjugate
    (U : sectionSpace ≃ₗ[ℝ] sectionSpace)
    (e : Vec → Vec) (he : Function.Surjective e) (a : Vec → ℝ)
    (ha : ∀ z, a z ≠ 0)
    (htransport : ∀ z f, U (energy z f) = a z • energy (e z) (U f)) :
    (∀ c : ℂ, ∀ f, U (c • f) = c • U f) ∨
      (∀ c : ℂ, ∀ f, U (c • f) = star c • U f) := by
  letI : Nontrivial sectionSpace := coordinateEquiv.symm.toEquiv.nontrivial
  exact complex_or_conjugate energy commutant_scalar U e he a ha htransport

end ActualCompact

end Drk.FPL.RealEvaluationNormalizer
