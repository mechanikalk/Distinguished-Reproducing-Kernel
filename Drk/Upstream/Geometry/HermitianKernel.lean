import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.NNReal.Basic

/-!
# Hermitian Kernels

This file contains a small upstream-candidate vocabulary for Hermitian positive
kernels. It is intentionally independent of the fixed point law paper.
-/

namespace Drk
namespace Upstream

open scoped BigOperators

universe u

/-- A Hermitian positive kernel on a type `α`.

The positivity condition is stated for all finite Gram sums indexed by `Fin n`.
This is a lightweight starting point for reproducing kernel and Bergman kernel
formalizations.
-/
structure HermitianKernel (α : Type u) where
  toFun : α -> α -> Complex
  hermitian : ∀ x y, toFun y x = star (toFun x y)
  positive :
    ∀ (n : Nat) (x : Fin n -> α) (c : Fin n -> Complex),
      0 ≤ Complex.re (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * toFun (x i) (x j))

instance {α : Type u} : CoeFun (HermitianKernel α) (fun _ => α -> α -> Complex) where
  coe K := K.toFun

theorem HermitianKernel.hermitian_apply {α : Type u} (K : HermitianKernel α) (x y : α) :
    K y x = star (K x y) :=
  K.hermitian x y

theorem HermitianKernel.positive_gram {α : Type u} (K : HermitianKernel α)
    (n : Nat) (x : Fin n -> α) (c : Fin n -> Complex) :
    0 ≤ Complex.re (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * K (x i) (x j)) :=
  K.positive n x c

namespace HermitianKernel

/-- The zero Hermitian positive kernel. -/
protected def zero {α : Type u} : HermitianKernel α where
  toFun _ _ := 0
  hermitian _ _ := by simp
  positive _ _ _ := by simp

instance {α : Type u} : Zero (HermitianKernel α) where
  zero := HermitianKernel.zero

@[simp]
theorem zero_apply {α : Type u} (x y : α) :
    (0 : HermitianKernel α) x y = 0 :=
  rfl

/-- The pointwise sum of Hermitian positive kernels. -/
protected def add {α : Type u} (K L : HermitianKernel α) : HermitianKernel α where
  toFun x y := K x y + L x y
  hermitian x y := by
    rw [K.hermitian x y, L.hermitian x y]
    exact (star_add (K x y) (L x y)).symm
  positive n x c := by
    simpa [mul_add, Finset.sum_add_distrib, Complex.add_re] using
      add_nonneg (K.positive n x c) (L.positive n x c)

instance {α : Type u} : Add (HermitianKernel α) where
  add := HermitianKernel.add

@[simp]
theorem add_apply {α : Type u} (K L : HermitianKernel α) (x y : α) :
    (K + L) x y = K x y + L x y :=
  rfl

/-- Multiplication of a Hermitian positive kernel by a nonnegative real scalar. -/
protected noncomputable def nnrealSMul {α : Type u} (r : NNReal) (K : HermitianKernel α) :
    HermitianKernel α where
  toFun x y := (r : ℝ) * K x y
  hermitian x y := by
    rw [K.hermitian x y]
    simp [star_mul, mul_comm]
  positive n x c := by
    have hK := K.positive n x c
    have hr : 0 ≤ (r : ℝ) := r.property
    calc
      0 ≤ (r : ℝ) *
          Complex.re
            (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * K (x i) (x j)) :=
        mul_nonneg hr hK
      _ = Complex.re
            (∑ i : Fin n, ∑ j : Fin n,
              star (c i) * c j * ((r : ℝ) * K (x i) (x j))) := by
        rw [← Complex.re_ofReal_mul]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _hj
        ac_rfl

@[simp]
theorem nnrealSMul_apply {α : Type u} (r : NNReal) (K : HermitianKernel α) (x y : α) :
    K.nnrealSMul r x y = (r : ℝ) * K x y :=
  rfl

/-- The rank-one Hermitian positive kernel induced by a complex-valued feature map. -/
noncomputable def rankOne {α : Type u} (f : α -> Complex) : HermitianKernel α where
  toFun x y := star (f x) * f y
  hermitian x y := by
    simp [star_mul, mul_comm]
  positive n x c := by
    let s : Complex := ∑ i : Fin n, c i * f (x i)
    have hgram :
        (∑ i : Fin n, ∑ j : Fin n,
            star (c i) * c j * (star (f (x i)) * f (x j))) = star s * s := by
      calc
        (∑ i : Fin n, ∑ j : Fin n,
            star (c i) * c j * (star (f (x i)) * f (x j)))
            = ∑ i : Fin n, ∑ j : Fin n,
                star (c i * f (x i)) * (c j * f (x j)) := by
              apply Finset.sum_congr rfl
              intro i _hi
              apply Finset.sum_congr rfl
              intro j _hj
              simp [star_mul, mul_assoc, mul_left_comm, mul_comm]
        _ = (∑ i : Fin n, star (c i * f (x i))) *
              (∑ j : Fin n, c j * f (x j)) := by
              rw [Finset.sum_mul_sum]
        _ = star s * s := by
              simp [s, map_sum]
    rw [hgram]
    simpa [Complex.normSq_eq_conj_mul_self] using Complex.normSq_nonneg s

@[simp]
theorem rankOne_apply {α : Type u} (f : α -> Complex) (x y : α) :
    rankOne f x y = star (f x) * f y :=
  rfl

/-- The constant-one Hermitian positive kernel. -/
noncomputable def one {α : Type u} : HermitianKernel α :=
  rankOne (fun _ : α => 1)

noncomputable instance {α : Type u} : One (HermitianKernel α) where
  one := HermitianKernel.one

@[simp]
theorem one_apply {α : Type u} (x y : α) :
    (1 : HermitianKernel α) x y = 1 := by
  change star ((fun _ : α => (1 : Complex)) x) * (fun _ : α => (1 : Complex)) y = 1
  simp

/-- The finite Gram quadratic form attached to a Hermitian kernel. -/
def gramQuadratic {α : Type u} (K : HermitianKernel α)
    (n : Nat) (x : Fin n -> α) (c : Fin n -> Complex) : Complex :=
  ∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * K (x i) (x j)

theorem gramQuadratic_re_nonneg {α : Type u} (K : HermitianKernel α)
    (n : Nat) (x : Fin n -> α) (c : Fin n -> Complex) :
    0 ≤ Complex.re (K.gramQuadratic n x c) :=
  K.positive n x c

/-- Pull a Hermitian positive kernel back along an arbitrary function. -/
def pullback {α β : Type u} (K : HermitianKernel α) (f : β -> α) : HermitianKernel β where
  toFun x y := K (f x) (f y)
  hermitian x y := K.hermitian (f x) (f y)
  positive n x c := K.positive n (fun i => f (x i)) c

@[simp]
theorem pullback_apply {α β : Type u} (K : HermitianKernel α) (f : β -> α) (x y : β) :
    K.pullback f x y = K (f x) (f y) :=
  rfl

/-- The diagonal value of a Hermitian kernel. -/
def diagonal {α : Type u} (K : HermitianKernel α) (x : α) : Complex :=
  K x x

@[simp]
theorem diagonal_apply {α : Type u} (K : HermitianKernel α) (x : α) :
    K.diagonal x = K x x :=
  rfl

@[simp]
theorem add_diagonal {α : Type u} (K L : HermitianKernel α) (x : α) :
    (K + L).diagonal x = K.diagonal x + L.diagonal x :=
  rfl

/-- The real diagonal of a sum is the sum of real diagonals. -/
theorem add_diagonal_re {α : Type u} (K L : HermitianKernel α) (x : α) :
    Complex.re ((K + L).diagonal x) =
      Complex.re (K.diagonal x) + Complex.re (L.diagonal x) :=
  rfl

@[simp]
theorem nnrealSMul_diagonal {α : Type u}
    (r : NNReal) (K : HermitianKernel α) (x : α) :
    (K.nnrealSMul r).diagonal x = (r : ℝ) * K.diagonal x :=
  rfl

/-- The real diagonal of a nonnegative real scalar multiple scales by that
real scalar. -/
theorem nnrealSMul_diagonal_re {α : Type u}
    (r : NNReal) (K : HermitianKernel α) (x : α) :
    Complex.re ((K.nnrealSMul r).diagonal x) =
      (r : ℝ) * Complex.re (K.diagonal x) := by
  rw [nnrealSMul_diagonal, Complex.re_ofReal_mul]

/-- Positivity of the one-by-one Gram matrix gives nonnegative real diagonal. -/
theorem diagonal_re_nonneg {α : Type u} (K : HermitianKernel α) (x : α) :
    0 ≤ Complex.re (K.diagonal x) := by
  simpa [diagonal] using K.positive 1 (fun _ : Fin 1 => x) (fun _ : Fin 1 => 1)

/-- Strict positivity of diagonal values, a common extra hypothesis for kernels that induce
potentials. -/
def HasStrictlyPositiveDiagonal {α : Type u} (K : HermitianKernel α) : Prop :=
  ∀ x, 0 < Complex.re (K.diagonal x)

/-- Adding any Hermitian positive kernel to one with strictly positive
diagonal preserves strict diagonal positivity. -/
theorem add_hasStrictlyPositiveDiagonal_left {α : Type u}
    (K L : HermitianKernel α) (hK : K.HasStrictlyPositiveDiagonal) :
    (K + L).HasStrictlyPositiveDiagonal := by
  intro x
  rw [add_diagonal_re]
  exact add_pos_of_pos_of_nonneg (hK x) (L.diagonal_re_nonneg x)

/-- Adding a Hermitian positive kernel with strictly positive diagonal on the
right preserves strict diagonal positivity. -/
theorem add_hasStrictlyPositiveDiagonal_right {α : Type u}
    (K L : HermitianKernel α) (hL : L.HasStrictlyPositiveDiagonal) :
    (K + L).HasStrictlyPositiveDiagonal := by
  intro x
  rw [add_diagonal_re]
  exact add_pos_of_nonneg_of_pos (K.diagonal_re_nonneg x) (hL x)

/-- Positive nonnegative-real scaling preserves strict diagonal positivity. -/
theorem nnrealSMul_hasStrictlyPositiveDiagonal {α : Type u}
    (r : NNReal) (K : HermitianKernel α) (hr : 0 < r)
    (hK : K.HasStrictlyPositiveDiagonal) :
    (K.nnrealSMul r).HasStrictlyPositiveDiagonal := by
  intro x
  rw [nnrealSMul_diagonal_re]
  exact mul_pos (by exact_mod_cast hr : 0 < (r : ℝ)) (hK x)

/-- The diagonal of a rank-one kernel is the norm square of the feature. -/
theorem rankOne_diagonal {α : Type u} (f : α -> Complex) (x : α) :
    (rankOne f).diagonal x = star (f x) * f x :=
  rfl

/-- The real diagonal of a rank-one kernel is the feature norm square. -/
theorem rankOne_diagonal_re {α : Type u} (f : α -> Complex) (x : α) :
    Complex.re ((rankOne f).diagonal x) = Complex.normSq (f x) := by
  have h := congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := f x))
  simpa [rankOne_diagonal] using h.symm

/-- A nonvanishing feature map gives a rank-one kernel with strictly positive
diagonal. -/
theorem rankOne_hasStrictlyPositiveDiagonal {α : Type u}
    (f : α -> Complex) (hf : ∀ x, f x ≠ 0) :
    (rankOne f).HasStrictlyPositiveDiagonal := by
  intro x
  rw [rankOne_diagonal_re]
  exact Complex.normSq_pos.mpr (hf x)

/-- The constant-one kernel has strictly positive diagonal. -/
theorem one_hasStrictlyPositiveDiagonal {α : Type u} :
    (1 : HermitianKernel α).HasStrictlyPositiveDiagonal := by
  intro x
  simp [diagonal]

/-- Strict diagonal positivity is preserved by pullback. -/
theorem pullback_hasStrictlyPositiveDiagonal {α β : Type u}
    (K : HermitianKernel α) (f : β -> α)
    (hdiag : K.HasStrictlyPositiveDiagonal) :
    (K.pullback f).HasStrictlyPositiveDiagonal := by
  intro x
  exact hdiag (f x)

/-- A kernel normalized to have diagonal value `1` at a distinguished point. -/
def NormalizedAt {α : Type u} (K : HermitianKernel α) (basePoint : α) : Prop :=
  K.diagonal basePoint = 1

/-- The constant-one kernel is normalized at every base point. -/
theorem one_normalizedAt {α : Type u} (basePoint : α) :
    (1 : HermitianKernel α).NormalizedAt basePoint := by
  simp [NormalizedAt, diagonal]

/-- Normalization is preserved by pullback at a lifted base point. -/
theorem pullback_normalizedAt {α β : Type u} {K : HermitianKernel α}
    {f : β -> α} {basePoint : β}
    (h : K.NormalizedAt (f basePoint)) :
    (K.pullback f).NormalizedAt basePoint :=
  h

theorem normalizedAt_diagonal_re {α : Type u} {K : HermitianKernel α} {basePoint : α}
    (h : K.NormalizedAt basePoint) :
    Complex.re (K.diagonal basePoint) = 1 := by
  simp [NormalizedAt] at h
  simp [h]

end HermitianKernel

end Upstream
end Drk
