import SelbergZeta.MatrixFactors
import SelbergZeta.InvariantKernel
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Group.Conj

/-! The unitary-representation kernel in Selberg (1956), (2.2), and its character.
Absolute convergence is proved from scalar absolute convergence, not postulated
for the matrix sum. The geometric convergence estimates remain separate. -/

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace SelbergZeta

variable {G X n : Type*} [Group G] [MulAction G X] [Fintype n] [DecidableEq n]

def twistedKernel (ρ : G →* Matrix.unitaryGroup n ℂ) (k : X → X → ℂ)
    (x y : X) : Matrix n n ℂ := ∑' g : G, k x (g • y) • (ρ g : Matrix n n ℂ)

def unitaryCharacter (ρ : G →* Matrix.unitaryGroup n ℂ) (g : G) : ℂ :=
  (ρ g : Matrix n n ℂ).trace

theorem norm_unitary_matrix_le_one (U : Matrix.unitaryGroup n ℂ) :
    ‖(U : Matrix n n ℂ)‖ ≤ 1 := by
  cases isEmpty_or_nonempty n with
  | inl h => simp [Subsingleton.elim (U : Matrix n n ℂ) 0]
  | inr h => exact (CStarRing.norm_coe_unitary U).le

theorem norm_unitaryCharacter_le (ρ : G →* Matrix.unitaryGroup n ℂ) (g : G) :
    ‖unitaryCharacter ρ g‖ ≤ Fintype.card n := by
  unfold unitaryCharacter Matrix.trace
  calc
    _ ≤ ∑ i : n, ‖(ρ g : Matrix n n ℂ) i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
      entry_norm_bound_of_unitary (ρ g).property i i
    _ = _ := by simp

theorem unitaryCharacter_conj (ρ : G →* Matrix.unitaryGroup n ℂ) (g h : G) :
    unitaryCharacter ρ (g * h * g⁻¹) = unitaryCharacter ρ h := by
  unfold unitaryCharacter
  simp only [map_mul, Submonoid.coe_mul]
  rw [Matrix.trace_mul_cycle]
  have hg : (ρ g⁻¹ : Matrix n n ℂ) * (ρ g : Matrix n n ℂ) = 1 := by
    rw [← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one, Submonoid.coe_one]
  rw [hg, Matrix.one_mul]

theorem unitaryCharacter_eq_of_isConj (ρ : G →* Matrix.unitaryGroup n ℂ)
    {g h : G} (hgh : IsConj g h) : unitaryCharacter ρ g = unitaryCharacter ρ h := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp hgh
  exact (unitaryCharacter_conj ρ a g).symm

/-- The character is a well-defined function of the conjugacy class. -/
def conjugacyCharacter (ρ : G →* Matrix.unitaryGroup n ℂ) : ConjClasses G → ℂ :=
  Quotient.lift (unitaryCharacter ρ) (fun _ _ h ↦ unitaryCharacter_eq_of_isConj ρ h)

theorem conjugacyCharacter_mk (ρ : G →* Matrix.unitaryGroup n ℂ) (g : G) :
    conjugacyCharacter ρ (ConjClasses.mk g) = unitaryCharacter ρ g := rfl

theorem summable_norm_twistedKernel_terms (ρ : G →* Matrix.unitaryGroup n ℂ)
    (k : X → X → ℂ) (x y : X) (hs : Summable fun g : G ↦ ‖k x (g • y)‖) :
    Summable fun g : G ↦ ‖k x (g • y) • (ρ g : Matrix n n ℂ)‖ := by
  apply hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro g
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_unitary_matrix_le_one (ρ g))

theorem twistedKernel_left_covariance (ρ : G →* Matrix.unitaryGroup n ℂ)
    {k : X → X → ℂ} (hk : IsPointPairInvariant (G := G) k)
    (g : G) (x y : X) (hs : Summable fun h : G ↦ ‖k x (h • y)‖) :
    twistedKernel ρ k (g • x) y = (ρ g : Matrix n n ℂ) * twistedKernel ρ k x y := by
  unfold twistedKernel
  rw [← (Equiv.mulLeft g).tsum_eq
    (fun h : G ↦ k (g • x) (h • y) • (ρ h : Matrix n n ℂ))]
  simp only [Equiv.coe_mulLeft, mul_smul, hk g, map_mul, Submonoid.coe_mul]
  have hsum := (summable_norm_twistedKernel_terms ρ k x y hs).of_norm
  simpa only [Matrix.mul_smul] using hsum.tsum_mul_left (ρ g : Matrix n n ℂ)

theorem twistedKernel_right_covariance (ρ : G →* Matrix.unitaryGroup n ℂ)
    (k : X → X → ℂ) (g : G) (x y : X)
    (hs : Summable fun h : G ↦ ‖k x (h • y)‖) :
    twistedKernel ρ k x (g • y) = twistedKernel ρ k x y * (ρ g⁻¹ : Matrix n n ℂ) := by
  unfold twistedKernel
  rw [← (Equiv.mulRight g⁻¹).tsum_eq
    (fun h : G ↦ k x (h • (g • y)) • (ρ h : Matrix n n ℂ))]
  simp only [Equiv.coe_mulRight, mul_smul, inv_smul_smul, map_mul, Submonoid.coe_mul]
  have hsum := (summable_norm_twistedKernel_terms ρ k x y hs).of_norm
  simpa only [Matrix.smul_mul] using hsum.tsum_mul_right (ρ g⁻¹ : Matrix n n ℂ)

/-- Taking a matrix trace commutes with the absolutely convergent kernel sum. -/
theorem trace_twistedKernel (ρ : G →* Matrix.unitaryGroup n ℂ)
    (k : X → X → ℂ) (x y : X) (hs : Summable fun g : G ↦ ‖k x (g • y)‖) :
    (twistedKernel ρ k x y).trace = ∑' g : G, k x (g • y) * unitaryCharacter ρ g := by
  let L := (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap
  have h := ((summable_norm_twistedKernel_terms ρ k x y hs).of_norm.hasSum.mapL L).tsum_eq
  simpa only [L, LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply,
    Matrix.trace_smul, smul_eq_mul, twistedKernel, unitaryCharacter] using h.symm

end SelbergZeta
