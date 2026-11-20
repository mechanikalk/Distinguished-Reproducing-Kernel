import Particles.UnitaryTools
import Particles.ScalarDescent
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-! Matrix spanning and irreducibility derived for the existing carrier group.
No color multiplets are supplied as assumptions. -/
noncomputable section
set_option autoImplicit false
namespace Particles.ColorMatrixSpan
open Particles.UnitaryTools
open scoped Matrix.Norms.L2Operator

/-- Unitaries span every complex matrix space. -/
theorem unitary_span (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    Submodule.span ℂ (Set.range (fun A : U n => A.val)) = ⊤ := by
  have h : Set.range (fun A : U n => A.val) = (unitary (Matrix n n ℂ) : Set _) := by
    ext A
    exact ⟨fun ⟨B, hB⟩ => hB ▸ B.property, fun hA => ⟨⟨A, hA⟩, rfl⟩⟩
  rw [h]
  letI : CStarAlgebra (Matrix n n ℂ) := {}
  exact CStarAlgebra.span_unitary (Matrix n n ℂ)

/-- A cube root of the determinant removes it by scalar multiplication. -/
theorem scalar_special_factorization (A : U CarrierIndex) :
    ∃ (z : Circle) (B : SU CarrierIndex), A.val = (z : ℂ) • B.val.val := by
  let z := sixthRoot (det CarrierIndex A) ^ 2
  have hz : z ^ 3 = det CarrierIndex A := by
    dsimp [z]
    rw [← pow_mul]
    exact sixthRoot_pow _
  let B : SU CarrierIndex := ⟨scalar CarrierIndex z⁻¹ * A, by
    change det CarrierIndex _ = 1
    simp only [map_mul, det_scalar, Fintype.card_sum, Fintype.card_fin, inv_pow]
    norm_num only
    rw [hz, inv_mul_cancel]⟩
  refine ⟨z, B, ?_⟩
  change A.val = (z : ℂ) • (((z⁻¹ : Circle) : ℂ) • 1 * A.val)
  simp [smul_smul, z.coe_ne_zero]

/-- The determinant-one carrier matrices already span all nine matrix coordinates. -/
theorem special_span :
    Submodule.span ℂ (Set.range (fun A : SU CarrierIndex => A.val.val)) = ⊤ := by
  apply top_unique
  rw [← unitary_span CarrierIndex]
  apply Submodule.span_le.mpr
  rintro _ ⟨A, rfl⟩
  obtain ⟨z, B, hB⟩ := scalar_special_factorization A
  change A.val ∈ Submodule.span ℂ (Set.range (fun A : SU CarrierIndex => A.val.val))
  rw [hB]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨B, rfl⟩)

abbrev Vector := CarrierIndex → ℂ

def fundamental (A : SU CarrierIndex) : Vector →ₗ[ℂ] Vector :=
  Matrix.mulVecLin A.val.val

/-- Invariance under SU(3) implies invariance under its full matrix span. -/
theorem invariant_all_matrices (W : Submodule ℂ Vector)
    (hW : ∀ A v, v ∈ W → fundamental A v ∈ W) (M : Matrix CarrierIndex CarrierIndex ℂ)
    (v : Vector) (hv : v ∈ W) : M.mulVec v ∈ W := by
  have hM : M ∈ Submodule.span ℂ (Set.range (fun A : SU CarrierIndex => A.val.val)) := by
    rw [special_span]; trivial
  induction hM using Submodule.span_induction with
  | mem M hM => obtain ⟨A, rfl⟩ := hM; exact hW A v hv
  | zero => simpa only [Matrix.zero_mulVec] using W.zero_mem
  | add M N _ _ hM hN => simpa only [Matrix.add_mulVec] using W.add_mem hM hN
  | smul z M _ hM => simpa only [Matrix.smul_mulVec] using W.smul_mem z hM

/-- The three-component carrier action is irreducible, proved from matrix spanning. -/
theorem fundamental_irreducible : ScalarDescent.IrreducibleAction fundamental := by
  intro W hW
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  have hex : ∃ v : Vector, v ∈ W ∧ v ≠ 0 := by
    by_contra hn
    push Not at hn
    apply h
    apply le_antisymm
    · intro v hv
      simp [hn v hv]
    · exact bot_le
  obtain ⟨v, hv, hv0⟩ := hex
  have hi : ∃ i, v i ≠ 0 := by
    by_contra hi
    push Not at hi
    exact hv0 (funext hi)
  obtain ⟨i, hi⟩ := hi
  apply top_unique
  intro w _
  let M : Matrix CarrierIndex CarrierIndex ℂ := fun a b => if b = i then w a / v i else 0
  have hw : M.mulVec v = w := by
    funext a
    simp [M, Matrix.mulVec, dotProduct, hi]
  rw [← hw]
  exact invariant_all_matrices W hW M v hv

theorem fundamental_dimension : Module.finrank ℂ Vector = 3 := by simp [Vector]

end Particles.ColorMatrixSpan
