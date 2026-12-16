import Drk.Papers.NoFreeParameters.BoundaryInvariantLine
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Explicit real-line obstructions for coordinate-plane quarter-turns.

The three- and seven-dimensional specializations are representation-level
obstructions. Identifying these rotations with symmetries of an actual
quaternionic or octonionic datum remains a separate geometric supplier.
An invariant unoriented line is excluded, not merely a fixed vector.
-/

noncomputable section
namespace Drk.FPL.VerticalRotationObstruction

private def turn {n : ℕ} (i j : Fin n) (v : Fin n → ℝ) (k : Fin n) : ℝ :=
  if k = i then -v j else if k = j then v i else v k

/-- A coordinate-plane quarter-turn; reversing the ordered coordinates is its inverse. -/
-- Review role: SUPPORT | VerticalRotationObstruction.rotation
def rotation {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun := turn i j
  invFun := turn j i
  left_inv v := by
    funext k
    by_cases hki : k = i
    · subst k; simp [turn, hij, hij.symm]
    · by_cases hkj : k = j
      · subst k; simp [turn]
      · simp [turn, hki, hkj]
  right_inv v := by
    funext k
    by_cases hki : k = i
    · subst k; simp [turn]
    · by_cases hkj : k = j
      · subst k; simp [turn, hij, hij.symm]
      · simp [turn, hki, hkj]
  map_add' v w := by
    funext k
    simp only [turn, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c v := by
    funext k
    simp only [turn, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

-- Review role: SUPPORT | VerticalRotationObstruction.rotation_apply
theorem rotation_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : Fin n → ℝ)
    (k : Fin n) :
    rotation i j hij v k = if k = i then -v j else if k = j then v i else v k := rfl

-- Review role: SUPPORT | VerticalRotationObstruction.rotation_apply_left
theorem rotation_apply_left {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : Fin n → ℝ) :
    rotation i j hij v i = -v j := by simp [rotation, turn]

-- Review role: SUPPORT | VerticalRotationObstruction.rotation_apply_right
theorem rotation_apply_right {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : Fin n → ℝ) :
    rotation i j hij v j = v i := by simp [rotation, turn, hij.symm]

/-- The explicit inverse uses the opposite quarter-turn. -/
-- Review role: SUPPORT | VerticalRotationObstruction.rotation_symm
theorem rotation_symm {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (rotation i j hij).symm = rotation j i hij.symm := by
  ext v k
  rfl

/-- These are orthogonal transformations of the Euclidean Gram pairing. -/
-- Review role: SUPPORT | VerticalRotationObstruction.rotation_preserves_gram
theorem rotation_preserves_gram {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (v w : Fin n → ℝ) :
    (∑ k, rotation i j hij v k * rotation i j hij w k) = ∑ k, v k * w k := by
  apply Fintype.sum_equiv (Equiv.swap i j)
  intro k
  simp only [rotation_apply, Equiv.swap_apply_def]
  split_ifs <;> ring

/-- A quarter-turn through a nonzero coordinate cannot preserve the vector's real line. -/
-- Review role: MAIN | VerticalRotationObstruction.rotation_not_mem_span
theorem rotation_not_mem_span {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (v : Fin n → ℝ) (hvi : v i ≠ 0) :
    rotation i j hij v ∉ Submodule.span ℝ {v} := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  have hi := congrFun hc i
  have hj := congrFun hc j
  simp only [Pi.smul_apply, smul_eq_mul, rotation_apply_left] at hi
  simp only [Pi.smul_apply, smul_eq_mul, rotation_apply_right] at hj
  have hm : (c ^ 2 + 1) * v i = 0 := by
    linear_combination c * hi - hj
  have hz : c ^ 2 + 1 = 0 := (mul_eq_zero.mp hm).resolve_right hvi
  nlinarith [sq_nonneg c]

/-- Every nonzero vector in dimension at least two has a line-moving quarter-turn. -/
-- Review role: MAIN | VerticalRotationObstruction.exists_rotation_not_mem_span
theorem exists_rotation_not_mem_span {n : ℕ} (hn : 2 ≤ n) {v : Fin n → ℝ}
    (hv : v ≠ 0) :
    ∃ (i j : Fin n) (hij : i ≠ j), rotation i j hij v ∉ Submodule.span ℝ {v} := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨i, j, hj.symm, rotation_not_mem_span i j hj.symm v hi⟩

/-- All oriented coordinate planes, represented by their quarter-turns. -/
-- Review role: SUPPORT | VerticalRotationObstruction.coordinateRotations
def coordinateRotations (n : ℕ)
    (p : {p : Fin n × Fin n // p.1 ≠ p.2}) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  rotation p.val.1 p.val.2 p.property

/-- No unoriented real line is invariant under all coordinate-plane quarter-turns. -/
-- Review role: MAIN | VerticalRotationObstruction.no_invariant_line
theorem no_invariant_line {n : ℕ} (hn : 2 ≤ n) :
    ¬ BoundaryInvariantLine.HasInvariantLine (coordinateRotations n) := by
  rw [BoundaryInvariantLine.hasInvariantLine_iff]
  rintro ⟨v, hv, hfix⟩
  obtain ⟨i, j, hij, hmoved⟩ := exists_rotation_not_mem_span hn hv
  exact hmoved (hfix ⟨(i, j), hij⟩)

/-- In this specified family of real rotation representations, an invariant
real line forces the represented response space itself to have dimension one. -/
-- Review role: MAIN | VerticalRotationObstruction.dimension_eq_one_of_rotation_invariant_line
theorem dimension_eq_one_of_rotation_invariant_line {n : ℕ}
    (hline : BoundaryInvariantLine.HasInvariantLine (coordinateRotations n)) : n = 1 := by
  have hnlt : n < 2 := by
    by_contra! hn
    exact no_invariant_line hn hline
  have hnzero : n ≠ 0 := by
    intro hn
    subst n
    exact BoundaryInvariantLine.not_hasInvariantLine_of_subsingleton hline
  omega

/-- A geometric symmetry family needs only to supply these coordinate rotations.
This hypothesis concerns the same real vertical representation as the readout. -/
-- Review role: BRIDGE | VerticalRotationObstruction.no_invariant_line_of_contains_rotations
theorem no_invariant_line_of_contains_rotations {n : ℕ} (hn : 2 ≤ n)
    {G : Type*} (rho : G → (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hrot : ∀ (i j : Fin n) (hij : i ≠ j), ∃ g, rho g = rotation i j hij) :
    ¬ BoundaryInvariantLine.HasInvariantLine rho := by
  rw [BoundaryInvariantLine.hasInvariantLine_iff]
  rintro ⟨v, hv, hfix⟩
  obtain ⟨i, j, hij, hmoved⟩ := exists_rotation_not_mem_span hn hv
  obtain ⟨g, hg⟩ := hrot i j hij
  exact hmoved (hg ▸ hfix g)

/-- The standard three-dimensional real rotation representation has no invariant line. -/
-- Review role: BRIDGE | VerticalRotationObstruction.three_dimensional_no_invariant_line
theorem three_dimensional_no_invariant_line :
    ¬ BoundaryInvariantLine.HasInvariantLine (coordinateRotations 3) :=
  no_invariant_line (by decide)

/-- The standard seven-dimensional real rotation representation has no invariant line. -/
-- Review role: BRIDGE | VerticalRotationObstruction.seven_dimensional_no_invariant_line
theorem seven_dimensional_no_invariant_line :
    ¬ BoundaryInvariantLine.HasInvariantLine (coordinateRotations 7) :=
  no_invariant_line (by decide)

end Drk.FPL.VerticalRotationObstruction
