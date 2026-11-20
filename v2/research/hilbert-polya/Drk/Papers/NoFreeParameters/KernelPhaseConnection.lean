import Mathlib.Analysis.Calculus.Deriv.Star
import Drk.Papers.NoFreeParameters.ActualKernelChernJet
import Drk.Papers.NoFreeParameters.KernelMixedResponse

/-!
Paper-only extract: derive the local scalar connection coefficient from
real directional derivatives of the maintained kernel. The general coefficient
identities and actual_coefficient_eq retain their original statements/proofs.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.KernelPhaseConnection

section RealBase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local coefficient defined by real derivatives in the two kernel slots.
Applications supply their differentiability and the nonzero diagonal. -/
-- Review role: SUPPORT | KernelPhaseConnection.coefficient
def coefficient (K : E → E → ℂ) (x v : E) : ℂ :=
  (deriv (fun t : ℝ => K x (x + t • v)) 0 -
    deriv (fun t : ℝ => K (x + t • v) x) 0) / (2 * K x x)

/-- The calculated derivatives, not a prescribed connection formula,
determine the coefficient. -/
-- Review role: BRIDGE | KernelPhaseConnection.coefficient_of_derivatives
theorem coefficient_of_derivatives (K : E → E → ℂ) (x v : E) (d₁ d₂ : ℂ)
    (h₁ : HasDerivAt (fun t : ℝ => K (x + t • v) x) d₁ 0)
    (h₂ : HasDerivAt (fun t : ℝ => K x (x + t • v)) d₂ 0) :
    coefficient K x v = (d₂ - d₁) / (2 * K x x) := by
  rw [coefficient, h₁.deriv, h₂.deriv]

end RealBase

open KernelJetCarrier KernelMixedResponse GlobalReturnSuccessor
open ActualKernelChernJet

private theorem kernel_hermitian (compact : Bool) (z w : Vec) :
    kernel compact 3 z w = star (kernel compact 3 w z) := by
  have hov : overlap z w = star (overlap w z) := by simp [overlap, mul_comm]
  cases compact <;> simp [kernel, hov]

private theorem overlap_self (z : Vec) :
    overlap z z = ((∑ i, Complex.normSq (z i) : ℝ) : ℂ) := by
  simp [overlap, Complex.normSq_eq_conj_mul_self, mul_comm]

/-- Both actual slot derivatives are calculated from the same kernel at
an arbitrary regular diagonal point, using real affine variations. -/
-- Review role: MAIN | KernelPhaseConnection.actual_slot_derivatives
theorem actual_slot_derivatives (compact : Bool) (z v : Vec)
    (hchart : compact = false → 1 - overlap z z ≠ 0) :
    HasDerivAt (fun t : ℝ => kernel compact 3 (z + t • v) z)
      (star (firstResponse compact 3 z z v)) 0 ∧
    HasDerivAt (fun t : ℝ => kernel compact 3 z (z + t • v))
      (firstResponse compact 3 z z v) 0 := by
  have h := kernel_label_derivative compact 1 z z v hchart
  refine ⟨?_, h⟩
  convert h.star using 1
  funext t
  exact kernel_hermitian compact _ _

/-- The Chern coefficient's Hermitian-pairing formula is derived from
the actual kernel's two directional derivatives and its diagonal value. -/
-- Review role: MAIN | KernelPhaseConnection.actual_coefficient_eq
theorem actual_coefficient_eq (compact : Bool) (z v : Vec)
    (hregular : diagonalBase compact z ≠ 0) :
    coefficient (kernel compact 3) z v = unitaryConnection compact z v := by
  have hchart : compact = false → 1 - overlap z z ≠ 0 := by
    intro hc
    subst compact
    rw [overlap_self]
    exact_mod_cast hregular
  obtain ⟨h₁, h₂⟩ := actual_slot_derivatives compact z v hchart
  rw [coefficient_of_derivatives _ _ _ _ _ h₁ h₂]
  have hs : star (overlap z v) = overlap v z := by simp [overlap, mul_comm]
  have hn : star (overlap z z) = overlap z z := by rw [overlap_self]; simp
  cases compact
  · have hb : (1 : ℂ) - overlap z z ≠ 0 := hchart rfl
    have hbase : ((diagonalBase false z : ℝ) : ℂ) = 1 - overlap z z := by
      simp [diagonalBase, overlap_self]
    simp only [firstResponse, kernel, Bool.false_eq_true, ↓reduceIte,
      Nat.cast_ofNat, star_div₀, star_mul, star_pow, star_sub, star_one, hn, hs,
      show star (3 : ℂ) = 3 by norm_num]
    unfold unitaryConnection
    push_cast
    rw [hbase]
    field_simp
    ring
  · have hbase : ((diagonalBase true z : ℝ) : ℂ) = 1 + overlap z z := by
      simp [diagonalBase, overlap_self]
    have hb : (1 : ℂ) + overlap z z ≠ 0 := by
      rw [← hbase]
      exact Complex.ofReal_ne_zero.mpr hregular
    simp only [firstResponse, kernel, ↓reduceIte, Nat.cast_ofNat, star_mul,
      star_pow, star_add, star_one, hn, hs, show star (3 : ℂ) = 3 by norm_num]
    unfold unitaryConnection
    push_cast
    rw [hbase]
    field_simp
    ring

end Drk.FPL.KernelPhaseConnection
