import NativeGaussianRational
import NativeJointGenericSentence
import Drk.Papers.NoFreeParameters.CarriedAnchorFrame
import Drk.Papers.NoFreeParameters.KernelJetCarrier

/-! Legacy comparison only: the separately constructed Gaussian rational field
embeds into the original complex coordinate realization. This module imports
Mathlib through the legacy realization; the concrete field does not import it.
The embedding is not asserted surjective, and no classification of all datum
realizations or construction of the complex completion is claimed here. -/

noncomputable section
namespace Concise.NativeGaussianComplexBridge

open NativeGaussianRational (Scalar)

def toComplex (a : Scalar) : ℂ := ⟨(a.re : ℝ), (a.im : ℝ)⟩

theorem toComplex_injective : Function.Injective toComplex := by
  intro a b h
  apply NativeGaussianRational.Scalar.ext
  · have hr := congrArg Complex.re h
    change (a.re : ℝ) = (b.re : ℝ) at hr
    exact_mod_cast hr
  · have hi := congrArg Complex.im h
    change (a.im : ℝ) = (b.im : ℝ) at hi
    exact_mod_cast hi

@[simp] theorem toComplex_zero : toComplex NativeGaussianRational.zero = 0 := by
  apply Complex.ext <;> simp [toComplex, NativeGaussianRational.zero]

@[simp] theorem toComplex_one : toComplex NativeGaussianRational.one = 1 := by
  apply Complex.ext <;> simp [toComplex, NativeGaussianRational.one]

@[simp] theorem toComplex_imag : toComplex NativeGaussianRational.imag = Complex.I := by
  apply Complex.ext <;> simp [toComplex, NativeGaussianRational.imag]

@[simp] theorem toComplex_ofRat (r : Rat) :
    toComplex (NativeGaussianRational.ofRat r) = (r : ℂ) := by
  apply Complex.ext <;> simp [toComplex, NativeGaussianRational.ofRat]

@[simp] theorem toComplex_add (a b : Scalar) :
    toComplex (NativeGaussianRational.add a b) = toComplex a + toComplex b := by
  apply Complex.ext <;> simp [toComplex, NativeGaussianRational.add]

@[simp] theorem toComplex_neg (a : Scalar) :
    toComplex (NativeGaussianRational.neg a) = -toComplex a := by
  apply Complex.ext <;> simp [toComplex, NativeGaussianRational.neg]

@[simp] theorem toComplex_sub (a b : Scalar) :
    toComplex (NativeGaussianRational.sub a b) = toComplex a - toComplex b := by
  simp [NativeGaussianRational.sub, sub_eq_add_neg]

@[simp] theorem toComplex_mul (a b : Scalar) :
    toComplex (NativeGaussianRational.mul a b) = toComplex a * toComplex b := by
  apply Complex.ext <;> simp [toComplex, NativeGaussianRational.mul,
    Complex.mul_re, Complex.mul_im]

@[simp] theorem toComplex_star (a : Scalar) :
    toComplex (NativeGaussianRational.star a) = star (toComplex a) := by
  apply Complex.ext <;> simp [toComplex, NativeGaussianRational.star]

/-- The positive rational norm is the restriction of the original norm. -/
theorem normSq_toComplex (a : Scalar) :
    Complex.normSq (toComplex a) = (NativeGaussianRational.norm a : ℝ) := by
  simp [Complex.normSq_apply, toComplex, NativeGaussianRational.norm]

theorem toComplex_ne_zero {a : Scalar} (h : a ≠ NativeGaussianRational.zero) :
    toComplex a ≠ 0 := by
  intro hz
  exact h (toComplex_injective (hz.trans toComplex_zero.symm))

@[simp] theorem toComplex_inv (a : Scalar) :
    toComplex (NativeGaussianRational.inv a) = (toComplex a)⁻¹ := by
  by_cases ha : a = NativeGaussianRational.zero
  · subst a
    rw [NativeGaussianRational.inv_zero, toComplex_zero, inv_zero]
  · apply mul_left_cancel₀ (toComplex_ne_zero ha)
    rw [← toComplex_mul, NativeGaussianRational.mul_inv_cancel ha,
      toComplex_one, mul_inv_cancel₀ (toComplex_ne_zero ha)]

@[simp] theorem toComplex_divide (a b : Scalar) :
    toComplex (NativeGaussianRational.divide a b) = toComplex a / toComplex b := by
  simp [NativeGaussianRational.divide, div_eq_mul_inv]

def scalarOps : NativeJointTypedMeaning.ScalarOps Scalar where
  zero := NativeGaussianRational.zero
  one := NativeGaussianRational.one
  neg := NativeGaussianRational.neg
  add := NativeGaussianRational.add
  mul := NativeGaussianRational.mul
  inv := NativeGaussianRational.inv
  star := NativeGaussianRational.star

abbrev Point := Scalar × Scalar

def pointToComplex (x : Point) : Fin 2 → ℂ :=
  ![toComplex x.1, toComplex x.2]

theorem pointToComplex_injective : Function.Injective pointToComplex := by
  intro x y h
  apply Prod.ext
  · apply toComplex_injective
    exact congrFun h 0
  · apply toComplex_injective
    exact congrFun h 1

/-- The native literal kernel and the full legacy kernel agree on the embedded
subgeometry, with the genuine constructed inverse on the negative face. -/
theorem native_kernel (face : Bool) (z w : Point) :
    toComplex (NativeJointGenericSentence.kernel (Index := Unit) scalarOps face z w) =
      Drk.FPL.KernelJetCarrier.kernel face 3 (pointToComplex z) (pointToComplex w) := by
  cases face <;>
    simp [NativeJointGenericSentence.kernel, scalarOps,
      Drk.FPL.KernelJetCarrier.kernel, Drk.FPL.KernelJetCarrier.overlap,
      Fin.sum_univ_two, pointToComplex, pow_succ, sub_eq_add_neg]

/-- This is the native companion expression on the constructed field. -/
def companion (δ : Scalar) (x : Point) : Point :=
  (NativeGaussianRational.neg (NativeGaussianRational.mul δ
      (NativeGaussianRational.star x.2)),
    NativeGaussianRational.mul δ (NativeGaussianRational.star x.1))

theorem companion_toComplex (δ : Scalar) (x : Point) :
    pointToComplex (companion δ x) =
      Drk.FPL.CarriedAnchorFrame.companion (toComplex δ) (pointToComplex x) := by
  funext i
  fin_cases i <;>
    simp [pointToComplex, companion, Drk.FPL.CarriedAnchorFrame.companion,
      neg_mul]

theorem phase_one_companion (x : Point) :
    pointToComplex (companion NativeGaussianRational.one x) =
      Drk.FPL.CarriedAnchorFrame.companion 1 (pointToComplex x) := by
  simpa only [toComplex_one] using companion_toComplex NativeGaussianRational.one x

end Concise.NativeGaussianComplexBridge
