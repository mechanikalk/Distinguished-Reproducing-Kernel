import Drk.Upstream.Geometry.HermitianKernel
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bergman Kernels

This file contains upstream-candidate vocabulary for Bergman kernels. It
packages the kernel-theoretic part first: a Bergman kernel is represented as a
Hermitian positive kernel with strictly positive diagonal, so that its logarithmic
potential is defined.
-/

namespace Drk
namespace Upstream

open scoped ComplexConjugate

universe u

/-- A Bergman kernel, abstracted as a Hermitian positive kernel whose diagonal is strictly
positive. This avoids committing yet to a particular measure-theoretic construction. -/
structure BergmanKernel (Ω : Type u) extends HermitianKernel Ω where
  diagonal_pos : toHermitianKernel.HasStrictlyPositiveDiagonal

instance {Ω : Type u} : CoeFun (BergmanKernel Ω) (fun _ => Ω -> Ω -> Complex) where
  coe K := K.toFun

namespace BergmanKernel

/-- Promote a Hermitian positive kernel with strictly positive diagonal to a Bergman kernel. -/
def ofHermitian {Ω : Type u} (K : HermitianKernel Ω)
    (hdiag : K.HasStrictlyPositiveDiagonal) : BergmanKernel Ω where
  toHermitianKernel := K
  diagonal_pos := hdiag

@[simp]
theorem ofHermitian_apply {Ω : Type u} (K : HermitianKernel Ω)
    (hdiag : K.HasStrictlyPositiveDiagonal) (z w : Ω) :
    ofHermitian K hdiag z w = K z w :=
  rfl

theorem hermitian_apply {Ω : Type u} (K : BergmanKernel Ω) (z w : Ω) :
    K w z = star (K z w) :=
  K.hermitian z w

theorem positive_gram {Ω : Type u} (K : BergmanKernel Ω)
    (n : Nat) (z : Fin n -> Ω) (c : Fin n -> Complex) :
    0 ≤ Complex.re (K.toHermitianKernel.gramQuadratic n z c) :=
  K.toHermitianKernel.gramQuadratic_re_nonneg n z c

/-- The real diagonal function of a Bergman kernel. -/
def diagonalReal {Ω : Type u} (K : BergmanKernel Ω) (z : Ω) : ℝ :=
  Complex.re (K z z)

@[simp]
theorem diagonalReal_eq_re_diagonal {Ω : Type u} (K : BergmanKernel Ω) (z : Ω) :
    K.diagonalReal z = Complex.re (K.toHermitianKernel.diagonal z) :=
  rfl

theorem diagonalReal_pos {Ω : Type u} (K : BergmanKernel Ω) (z : Ω) :
    0 < K.diagonalReal z :=
  K.diagonal_pos z

/-- The logarithmic potential associated to a Bergman kernel. -/
noncomputable def potential {Ω : Type u} (K : BergmanKernel Ω) (z : Ω) : ℝ :=
  Real.log (K.diagonalReal z)

@[simp]
theorem potential_apply {Ω : Type u} (K : BergmanKernel Ω) (z : Ω) :
    K.potential z = Real.log (K.diagonalReal z) :=
  rfl

/-- A normalization condition at a distinguished point. -/
def NormalizedAt {Ω : Type u} (K : BergmanKernel Ω) (basePoint : Ω) : Prop :=
  K basePoint basePoint = 1

theorem normalizedAt_iff_hermitian_normalizedAt {Ω : Type u}
    (K : BergmanKernel Ω) (basePoint : Ω) :
    K.NormalizedAt basePoint ↔ K.toHermitianKernel.NormalizedAt basePoint := by
  rfl

theorem normalizedAt_diagonalReal {Ω : Type u} {K : BergmanKernel Ω} {basePoint : Ω}
    (h : K.NormalizedAt basePoint) :
    K.diagonalReal basePoint = 1 := by
  unfold NormalizedAt at h
  simp [diagonalReal, h]

theorem potential_eq_zero_of_normalizedAt {Ω : Type u} {K : BergmanKernel Ω} {basePoint : Ω}
    (h : K.NormalizedAt basePoint) :
    K.potential basePoint = 0 := by
  rw [potential, normalizedAt_diagonalReal h, Real.log_one]

/-- The pointwise sum of Bergman kernels is again a Bergman kernel. -/
protected def add {Ω : Type u} (K L : BergmanKernel Ω) : BergmanKernel Ω :=
  ofHermitian (K.toHermitianKernel + L.toHermitianKernel)
    (HermitianKernel.add_hasStrictlyPositiveDiagonal_left
      K.toHermitianKernel L.toHermitianKernel K.diagonal_pos)

instance {Ω : Type u} : Add (BergmanKernel Ω) where
  add := BergmanKernel.add

@[simp]
theorem add_apply {Ω : Type u} (K L : BergmanKernel Ω) (z w : Ω) :
    (K + L) z w = K z w + L z w :=
  rfl

/-- The real diagonal of a Bergman-kernel sum is the sum of real diagonals. -/
theorem add_diagonalReal {Ω : Type u} (K L : BergmanKernel Ω) (z : Ω) :
    (K + L).diagonalReal z = K.diagonalReal z + L.diagonalReal z :=
  rfl

/-- A positive nonnegative-real scalar multiple of a Bergman kernel is again a
Bergman kernel. -/
noncomputable def nnrealSMul {Ω : Type u} (r : NNReal) (K : BergmanKernel Ω)
    (hr : 0 < r) : BergmanKernel Ω :=
  ofHermitian (K.toHermitianKernel.nnrealSMul r)
    (HermitianKernel.nnrealSMul_hasStrictlyPositiveDiagonal
      r K.toHermitianKernel hr K.diagonal_pos)

@[simp]
theorem nnrealSMul_apply {Ω : Type u} (r : NNReal) (K : BergmanKernel Ω)
    (hr : 0 < r) (z w : Ω) :
    K.nnrealSMul r hr z w = (r : ℝ) * K z w :=
  rfl

/-- The real diagonal of a positive scalar multiple scales by the scalar. -/
theorem nnrealSMul_diagonalReal {Ω : Type u} (r : NNReal)
    (K : BergmanKernel Ω) (hr : 0 < r) (z : Ω) :
    (K.nnrealSMul r hr).diagonalReal z = (r : ℝ) * K.diagonalReal z :=
  HermitianKernel.nnrealSMul_diagonal_re r K.toHermitianKernel z

/-- Pull a Bergman kernel back along a function, provided the pulled-back diagonal is strictly
positive. The positivity hypothesis is explicit because arbitrary functions need not preserve
nonemptiness or geometric domain assumptions in later specializations. -/
def pullback {Ω Ω' : Type u} (K : BergmanKernel Ω) (f : Ω' -> Ω)
    (hdiag : (K.toHermitianKernel.pullback f).HasStrictlyPositiveDiagonal) : BergmanKernel Ω' where
  toHermitianKernel := K.toHermitianKernel.pullback f
  diagonal_pos := hdiag

/-- Pull a Bergman kernel back along a function using the inherited strict
diagonal-positivity proof. -/
def pullback' {Ω Ω' : Type u} (K : BergmanKernel Ω) (f : Ω' -> Ω) :
    BergmanKernel Ω' :=
  K.pullback f
    (K.toHermitianKernel.pullback_hasStrictlyPositiveDiagonal f K.diagonal_pos)

@[simp]
theorem pullback_apply {Ω Ω' : Type u} (K : BergmanKernel Ω) (f : Ω' -> Ω)
    (hdiag : (K.toHermitianKernel.pullback f).HasStrictlyPositiveDiagonal) (z w : Ω') :
    K.pullback f hdiag z w = K (f z) (f w) :=
  rfl

@[simp]
theorem pullback'_apply {Ω Ω' : Type u} (K : BergmanKernel Ω) (f : Ω' -> Ω)
    (z w : Ω') :
    K.pullback' f z w = K (f z) (f w) :=
  rfl

/-- Normalization is preserved by Bergman-kernel pullback. -/
theorem pullback_normalizedAt {Ω Ω' : Type u} {K : BergmanKernel Ω}
    {f : Ω' -> Ω} {basePoint : Ω'}
    (h : K.NormalizedAt (f basePoint))
    (hdiag : (K.toHermitianKernel.pullback f).HasStrictlyPositiveDiagonal) :
    (K.pullback f hdiag).NormalizedAt basePoint := by
  simpa [NormalizedAt]

/-- Normalization is preserved by the canonical Bergman-kernel pullback. -/
theorem pullback'_normalizedAt {Ω Ω' : Type u} {K : BergmanKernel Ω}
    {f : Ω' -> Ω} {basePoint : Ω'}
    (h : K.NormalizedAt (f basePoint)) :
    (K.pullback' f).NormalizedAt basePoint := by
  simpa [pullback'] using
    pullback_normalizedAt (K := K) (f := f) (basePoint := basePoint) h
      (K.toHermitianKernel.pullback_hasStrictlyPositiveDiagonal f K.diagonal_pos)

/-- A nonvanishing complex-valued feature map induces a rank-one Bergman kernel. -/
noncomputable def rankOne {Ω : Type u} (f : Ω -> Complex) (hf : ∀ z, f z ≠ 0) :
    BergmanKernel Ω :=
  ofHermitian (HermitianKernel.rankOne f)
    (HermitianKernel.rankOne_hasStrictlyPositiveDiagonal f hf)

@[simp]
theorem rankOne_apply {Ω : Type u} (f : Ω -> Complex) (hf : ∀ z, f z ≠ 0) (z w : Ω) :
    rankOne f hf z w = star (f z) * f w :=
  rfl

/-- The constant-one Bergman kernel. -/
noncomputable def one {Ω : Type u} : BergmanKernel Ω :=
  ofHermitian (1 : HermitianKernel Ω)
    HermitianKernel.one_hasStrictlyPositiveDiagonal

noncomputable instance {Ω : Type u} : One (BergmanKernel Ω) where
  one := BergmanKernel.one

@[simp]
theorem one_apply {Ω : Type u} (z w : Ω) :
    (1 : BergmanKernel Ω) z w = 1 := by
  change (1 : HermitianKernel Ω) z w = 1
  simp

theorem one_normalizedAt {Ω : Type u} (basePoint : Ω) :
    (1 : BergmanKernel Ω).NormalizedAt basePoint := by
  simp [NormalizedAt]

@[simp]
theorem one_potential {Ω : Type u} (z : Ω) :
    (1 : BergmanKernel Ω).potential z = 0 := by
  exact potential_eq_zero_of_normalizedAt (K := (1 : BergmanKernel Ω))
    (one_normalizedAt z)

end BergmanKernel

end Upstream
end Drk
