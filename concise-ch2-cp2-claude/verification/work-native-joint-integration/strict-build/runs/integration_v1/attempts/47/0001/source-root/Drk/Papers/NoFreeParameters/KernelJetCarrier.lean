import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.NormNum

/-!
First kernel jets in the affine charts of the compact and noncompact complex
space forms. The normalized expressions are (1 + z·conj w)^p and
(1 - z·conj w)^(-p); the noncompact expression is used locally near w = 0,
where its denominator is nonzero. Both have the SAME first response there.

The carrier is constructed by differentiating the kernel, not postulated as
an unrelated vector space. The derivative assertions are pointwise in z. No
RKHS norm differentiability, global bundle identification, or full DRK action
is inferred from this finite chart calculation.
-/

noncomputable section
namespace Drk.FPL.KernelJetCarrier

variable {n : Type*} [Fintype n]

/-- The Hermitian coordinate pairing, linear in its first argument. -/
def overlap (z w : n → ℂ) : ℂ := ∑ i, z i * star (w i)

/-- Normalized compact polynomial / noncompact inverse polynomial chart kernel. -/
def kernel (compact : Bool) (p : ℕ) (z w : n → ℂ) : ℂ :=
  if compact then (1 + overlap z w) ^ p else ((1 - overlap z w) ^ p)⁻¹

/-- The kernel section labelled by w, evaluated at z. -/
def kernelSection (compact : Bool) (p : ℕ) (w : n → ℂ) : (n → ℂ) → ℂ :=
  fun z => kernel compact p z w

/-- The common first response, obtained by differentiating in the label. -/
def jet (p : ℕ) (v z : n → ℂ) : ℂ := (p : ℂ) * overlap z v

@[simp] theorem overlap_zero_right (z : n → ℂ) : overlap z 0 = 0 := by
  simp [overlap]

@[simp] theorem overlap_zero_left (v : n → ℂ) : overlap 0 v = 0 := by
  simp [overlap]

theorem overlap_add_right (z v w : n → ℂ) :
    overlap z (v + w) = overlap z v + overlap z w := by
  simp [overlap, mul_add, Finset.sum_add_distrib]

theorem overlap_real_smul_right (z v : n → ℂ) (t : ℝ) :
    overlap z (t • v) = (t : ℂ) * overlap z v := by
  simp [overlap, Complex.real_smul, Finset.mul_sum, mul_left_comm]

/-- The first-jet carrier is real-linear because the label is conjugate-linear. -/
def jetMap (p : ℕ) : (n → ℂ) →ₗ[ℝ] ((n → ℂ) → ℂ) where
  toFun := jet p
  map_add' v w := by
    ext z
    simp [jet, overlap_add_right, mul_add]
  map_smul' t v := by
    ext z
    change (p : ℂ) * overlap z (t • v) = t • ((p : ℂ) * overlap z v)
    rw [overlap_real_smul_right, Complex.real_smul]
    exact mul_left_comm _ _ _

@[simp] theorem jetMap_apply (p : ℕ) (v z : n → ℂ) :
    jetMap p v z = jet p v z := rfl

/-- Evaluation of the first jet at a fixed chart point is a continuous
real-linear functional on the finite coordinate carrier. -/
def jetEvaluation (p : ℕ) (z : n → ℂ) : (n → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap ((LinearMap.proj z).comp (jetMap p))

@[simp] theorem jetEvaluation_apply (p : ℕ) (z v : n → ℂ) :
    jetEvaluation p z v = jet p v z := rfl

/-- The normalized chart kernel is nonzero at the chart origin. -/
-- Review role: SUPPORT | KernelJetCarrier.kernel_origin
@[simp] theorem kernel_origin (compact : Bool) (p : ℕ) (z : n → ℂ) :
    kernel compact p z 0 = 1 := by
  cases compact <;> simp [kernel]

/-- Every first jet vanishes at the origin, unlike the normalized kernel. -/
-- Review role: SUPPORT | KernelJetCarrier.jet_origin
@[simp] theorem jet_origin (p : ℕ) (v : n → ℂ) : jet p v 0 = 0 := by
  simp [jet]

/-- Differentiating either kernel along a real label variation produces exactly
the same intrinsic jet. This is pointwise differentiation of evaluated sections. -/
-- Review role: BRIDGE | KernelJetCarrier.kernel_first_derivative
theorem kernel_first_derivative (compact : Bool) (p : ℕ) (z v : n → ℂ) :
    HasDerivAt (fun t : ℝ => kernel compact p z (t • v)) (jet p v z) 0 := by
  have hid := (hasDerivAt_id (0 : ℂ)).mul_const (overlap z v)
  cases compact
  · have hd := (((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub hid).pow p).inv (by simp)
    have hreal := hd.comp_ofReal (z := (0 : ℝ))
    simpa [kernel, jet, overlap_real_smul_right] using hreal
  · have hd := ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add hid).pow p
    have hreal := hd.comp_ofReal (z := (0 : ℝ))
    simpa [kernel, jet, overlap_real_smul_right] using hreal

/-- Every finite tangent direction is visible in the first kernel response when
the kernel exponent is nonzero; no response-exhaustion assumption is used. -/
-- Review role: BRIDGE | KernelJetCarrier.jetMap_injective
theorem jetMap_injective (p : ℕ) (hp : p ≠ 0) :
    Function.Injective (jetMap (n := n) p) := by
  classical
  intro v w h
  ext i
  have hi := congrFun h (Pi.single i 1)
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have hs : star (v i) = star (w i) := by
    apply mul_left_cancel₀ hpC
    simpa [jetMap, jet, overlap, Pi.single_apply] using hi
  exact star_injective hs

end Drk.FPL.KernelJetCarrier
