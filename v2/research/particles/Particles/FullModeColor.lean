import Particles.FullModeSpan

/-! Exact color decomposition of the faithful full-mode coordinate envelope.
Multiplicities count irreducible SU(3) summands in this derived linear readout;
they are not generation counts, particles, or spacetime-spin assignments. -/
noncomputable section
set_option autoImplicit false
namespace Particles.FullModeColor
open Particles.UnitaryTools Particles.FullModeCoordinates Particles.MatterRepresentation

abbrev SingletIndex (Index : Type*) := (FrameIndex × FrameIndex) ⊕ (Index × Fin 10)
abbrev Decomposed (Index : Type*) :=
  (CarrierIndex → ColorMatrixSpan.Vector) × (SingletIndex Index → ℂ)

variable (Index : Type*)

/-- Three placement columns, four frame entries, and all existing cubic coefficients. -/
def decomposition : Space Index ≃ₗ[ℂ] Decomposed Index where
  toFun x := (fun j i => x.1 i j,
    Sum.elim (fun ij => x.2.1 ij.1 ij.2) (fun ij => coordinates.symm (x.2.2 ij.1) ij.2))
  invFun y := (fun i j => y.1 j i, fun i j => y.2 (.inl (i, j)),
    fun i => coordinates (fun j => y.2 (.inr (i, j))))
  left_inv x := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext i; exact coordinates.apply_symm_apply _
  right_inv y := by
    apply Prod.ext
    · rfl
    · funext i
      rcases i with ⟨i, j⟩ | ⟨i, j⟩
      · rfl
      · exact congrFun (coordinates.symm_apply_apply (fun j => y.2 (.inr (i, j)))) j
  map_add' x y := by
    apply Prod.ext
    · rfl
    · funext i
      rcases i with ⟨i, j⟩ | ⟨i, j⟩
      · rfl
      · exact congrFun (map_add coordinates.symm (x.2.2 i) (y.2.2 i)) j
  map_smul' z x := by
    apply Prod.ext
    · rfl
    · funext i
      rcases i with ⟨i, j⟩ | ⟨i, j⟩
      · rfl
      · exact congrFun (map_smul coordinates.symm z (x.2.2 i)) j

def color (A : SU CarrierIndex) : DeterminantComparison.Group := RankPairQuotient.cover (A, 1, 1)

theorem color_pair (A : SU CarrierIndex) : (color A).val = (A.val, 1) := by
  apply Prod.ext <;> simp [color]

/-- The full-mode action contains a nontrivial color action on placement. -/
theorem color_action (A : SU CarrierIndex) (x : Space Index) :
    representation Index (color A) x = (A.val.val * x.1, x.2.1, x.2.2) := by
  apply Prod.ext
  · change (color A).val.1.val * x.1 * (SharedCarrierFrame.carrier (color A).val.2)⁻¹.val = _
    rw [color_pair]
    simp
  · apply Prod.ext
    · change (color A).val.2.val * x.2.1 = _
      rw [color_pair]
      exact one_mul _
    · funext i
      exact carrier_only_trivial (color A) (congrArg Prod.snd (color_pair A)) _

/-- Equivariant direct sum: one fundamental for each placement column, all else trivial. -/
theorem decomposition_equivariant (A : SU CarrierIndex) (x : Space Index) :
    decomposition Index (representation Index (color A) x) =
      (fun j => ColorMatrixSpan.fundamental A ((decomposition Index x).1 j),
        (decomposition Index x).2) := by
  rw [color_action]
  apply Prod.ext
  · funext j i; rfl
  · rfl

theorem fundamental_multiplicity : Fintype.card CarrierIndex = 3 := by decide

theorem singlet_multiplicity [Fintype Index] :
    Fintype.card (SingletIndex Index) = 4 + 10 * Fintype.card Index := by
  simp [SingletIndex, Nat.mul_comm]

theorem total_dimension [Fintype Index] :
    Module.finrank ℂ (Space Index) = 13 + 10 * Fintype.card Index := by
  rw [(decomposition Index).finrank_eq]
  simp [Decomposed, SingletIndex, ColorMatrixSpan.Vector,
    Module.finrank_pi_fintype, Nat.mul_comm]
  omega

theorem fundamental_irreducible :
    ScalarDescent.IrreducibleAction ColorMatrixSpan.fundamental :=
  ColorMatrixSpan.fundamental_irreducible

/-- The trivial scalar summands are also irreducible. -/
theorem singlet_irreducible : ScalarDescent.IrreducibleAction
    (fun _ : SU CarrierIndex => (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) := by
  intro W _
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  have hex : ∃ z : ℂ, z ∈ W ∧ z ≠ 0 := by
    by_contra hn
    push Not at hn
    apply h
    apply le_antisymm
    · intro z hz; simp [hn z hz]
    · exact bot_le
  obtain ⟨z, hz, hn⟩ := hex
  apply top_unique
  intro w _
  simpa [smul_eq_mul, hn] using W.smul_mem (w / z) hz

/-- Fundamental and scalar summands cannot be equivalent: dimensions differ. -/
theorem fundamental_not_singlet : IsEmpty (ColorMatrixSpan.Vector ≃ₗ[ℂ] ℂ) := by
  refine ⟨fun e => ?_⟩
  have h := e.finrank_eq
  rw [ColorMatrixSpan.fundamental_dimension] at h
  norm_num at h

end Particles.FullModeColor
