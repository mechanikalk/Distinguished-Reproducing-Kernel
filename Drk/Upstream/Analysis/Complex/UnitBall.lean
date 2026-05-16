import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Complex Unit Ball

This file defines a small upstream-candidate vocabulary for open and closed
unit balls in complex normed spaces.
-/

namespace Drk
namespace Upstream

open scoped BigOperators ComplexConjugate

universe u

/-- The open unit ball of a complex normed space. -/
def openUnitBall (E : Type u) [NormedAddCommGroup E] [NormedSpace Complex E] : Set E :=
  {z | ‖z‖ < 1}

/-- The closed unit ball of a complex normed space. -/
def closedUnitBall (E : Type u) [NormedAddCommGroup E] [NormedSpace Complex E] : Set E :=
  {z | ‖z‖ ≤ 1}

/-- The unit sphere, viewed as the boundary of the unit ball. -/
def unitSphere (E : Type u) [NormedAddCommGroup E] [NormedSpace Complex E] : Set E :=
  {z | ‖z‖ = 1}

theorem mem_openUnitBall {E : Type u} [NormedAddCommGroup E] [NormedSpace Complex E] (z : E) :
    z ∈ openUnitBall E ↔ ‖z‖ < 1 :=
  Iff.rfl

theorem mem_closedUnitBall {E : Type u} [NormedAddCommGroup E] [NormedSpace Complex E] (z : E) :
    z ∈ closedUnitBall E ↔ ‖z‖ ≤ 1 :=
  Iff.rfl

theorem mem_unitSphere {E : Type u} [NormedAddCommGroup E] [NormedSpace Complex E] (z : E) :
    z ∈ unitSphere E ↔ ‖z‖ = 1 :=
  Iff.rfl

theorem zero_mem_openUnitBall (E : Type u) [NormedAddCommGroup E] [NormedSpace Complex E] :
    (0 : E) ∈ openUnitBall E := by
  simp [openUnitBall]

theorem zero_mem_closedUnitBall (E : Type u) [NormedAddCommGroup E] [NormedSpace Complex E] :
    (0 : E) ∈ closedUnitBall E := by
  simp [closedUnitBall]

/-- The open unit ball as a subtype. -/
abbrev OpenUnitBall (E : Type u) [NormedAddCommGroup E] [NormedSpace Complex E] :=
  {z : E // z ∈ openUnitBall E}

/-- The closed unit ball as a subtype. -/
abbrev ClosedUnitBall (E : Type u) [NormedAddCommGroup E] [NormedSpace Complex E] :=
  {z : E // z ∈ closedUnitBall E}

/-- The unit sphere as a subtype. -/
abbrev UnitSphere (E : Type u) [NormedAddCommGroup E] [NormedSpace Complex E] :=
  {z : E // z ∈ unitSphere E}

namespace OpenUnitBall

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace Complex E]

/-- Construct a point of the open unit ball from a vector with norm less than one. -/
def mk (z : E) (hz : ‖z‖ < 1) : OpenUnitBall E :=
  ⟨z, hz⟩

@[simp]
theorem coe_mk (z : E) (hz : ‖z‖ < 1) :
    ((mk z hz : OpenUnitBall E) : E) = z :=
  rfl

@[ext]
theorem ext {z w : OpenUnitBall E} (h : (z : E) = w) : z = w :=
  Subtype.ext h

theorem norm_lt_one (z : OpenUnitBall E) : ‖(z : E)‖ < 1 :=
  z.property

theorem norm_le_one (z : OpenUnitBall E) : ‖(z : E)‖ ≤ 1 :=
  le_of_lt z.norm_lt_one

instance : Zero (OpenUnitBall E) where
  zero := ⟨0, zero_mem_openUnitBall E⟩

instance : Inhabited (OpenUnitBall E) where
  default := 0

@[simp]
theorem coe_zero : ((0 : OpenUnitBall E) : E) = 0 :=
  rfl

/-- Include the open unit ball into the closed unit ball. -/
def toClosedUnitBall (z : OpenUnitBall E) : ClosedUnitBall E :=
  ⟨z, z.norm_le_one⟩

@[simp]
theorem coe_toClosedUnitBall (z : OpenUnitBall E) :
    ((z.toClosedUnitBall : ClosedUnitBall E) : E) = z :=
  rfl

end OpenUnitBall

namespace ClosedUnitBall

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace Complex E]

/-- Construct a point of the closed unit ball from a vector with norm at most one. -/
def mk (z : E) (hz : ‖z‖ ≤ 1) : ClosedUnitBall E :=
  ⟨z, hz⟩

@[simp]
theorem coe_mk (z : E) (hz : ‖z‖ ≤ 1) :
    ((mk z hz : ClosedUnitBall E) : E) = z :=
  rfl

@[ext]
theorem ext {z w : ClosedUnitBall E} (h : (z : E) = w) : z = w :=
  Subtype.ext h

theorem norm_le_one (z : ClosedUnitBall E) : ‖(z : E)‖ ≤ 1 :=
  z.property

instance : Zero (ClosedUnitBall E) where
  zero := ⟨0, zero_mem_closedUnitBall E⟩

instance : Inhabited (ClosedUnitBall E) where
  default := 0

@[simp]
theorem coe_zero : ((0 : ClosedUnitBall E) : E) = 0 :=
  rfl

end ClosedUnitBall

namespace UnitSphere

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace Complex E]

/-- Construct a point of the unit sphere from a vector with norm one. -/
def mk (z : E) (hz : ‖z‖ = 1) : UnitSphere E :=
  ⟨z, hz⟩

@[simp]
theorem coe_mk (z : E) (hz : ‖z‖ = 1) :
    ((mk z hz : UnitSphere E) : E) = z :=
  rfl

@[ext]
theorem ext {z w : UnitSphere E} (h : (z : E) = w) : z = w :=
  Subtype.ext h

theorem norm_eq_one (z : UnitSphere E) : ‖(z : E)‖ = 1 :=
  z.property

theorem norm_le_one (z : UnitSphere E) : ‖(z : E)‖ ≤ 1 :=
  le_of_eq z.norm_eq_one

/-- Include the unit sphere into the closed unit ball. -/
def toClosedUnitBall (z : UnitSphere E) : ClosedUnitBall E :=
  ⟨z, z.norm_le_one⟩

@[simp]
theorem coe_toClosedUnitBall (z : UnitSphere E) :
    ((z.toClosedUnitBall : ClosedUnitBall E) : E) = z :=
  rfl

end UnitSphere

/-- Finite-dimensional complex coordinate space, used for ball-model specializations. -/
abbrev ComplexCoordinateSpace (n : Nat) :=
  Fin n -> Complex

/-- The standard Hermitian pairing on finite complex coordinate space. -/
noncomputable def complexCoordinateHermitian (n : Nat)
    (z w : ComplexCoordinateSpace n) : Complex :=
  ∑ i : Fin n, star (z i) * w i

/-- The standard coordinate Hermitian pairing is conjugate symmetric. -/
theorem complexCoordinateHermitian_conj_symm (n : Nat)
    (z w : ComplexCoordinateSpace n) :
    complexCoordinateHermitian n w z = star (complexCoordinateHermitian n z w) := by
  simp [complexCoordinateHermitian, star_mul, mul_comm]

/-- The standard coordinate Hermitian pairing is zero on the left at zero. -/
@[simp]
theorem complexCoordinateHermitian_zero_left (n : Nat)
    (w : ComplexCoordinateSpace n) :
    complexCoordinateHermitian n 0 w = 0 := by
  simp [complexCoordinateHermitian]

/-- The standard coordinate Hermitian pairing is zero on the right at zero. -/
@[simp]
theorem complexCoordinateHermitian_zero_right (n : Nat)
    (z : ComplexCoordinateSpace n) :
    complexCoordinateHermitian n z 0 = 0 := by
  simp [complexCoordinateHermitian]

/-- The open unit ball in `ℂ^n`, represented as functions `Fin n -> Complex`. -/
abbrev ComplexOpenUnitBall (n : Nat) :=
  OpenUnitBall (ComplexCoordinateSpace n)

/-- The closed unit ball in `ℂ^n`, represented as functions `Fin n -> Complex`. -/
abbrev ComplexClosedUnitBall (n : Nat) :=
  ClosedUnitBall (ComplexCoordinateSpace n)

/-- The unit sphere in `ℂ^n`, represented as functions `Fin n -> Complex`. -/
abbrev ComplexUnitSphere (n : Nat) :=
  UnitSphere (ComplexCoordinateSpace n)

/-- The standard Hermitian pairing restricted to the complex open unit ball. -/
noncomputable def complexBallHermitian (n : Nat)
    (z w : ComplexOpenUnitBall n) : Complex :=
  complexCoordinateHermitian n z w

/-- The complex-ball Hermitian pairing is conjugate symmetric. -/
theorem complexBallHermitian_conj_symm (n : Nat)
    (z w : ComplexOpenUnitBall n) :
    complexBallHermitian n w z = star (complexBallHermitian n z w) := by
  simpa [complexBallHermitian] using
    complexCoordinateHermitian_conj_symm n
      (z : ComplexCoordinateSpace n) (w : ComplexCoordinateSpace n)

/-- The complex-ball Hermitian pairing is zero on the left at the ball center. -/
@[simp]
theorem complexBallHermitian_zero_left (n : Nat)
    (w : ComplexOpenUnitBall n) :
    complexBallHermitian n 0 w = 0 := by
  simp [complexBallHermitian]

/-- The complex-ball Hermitian pairing is zero on the right at the ball center. -/
@[simp]
theorem complexBallHermitian_zero_right (n : Nat)
    (z : ComplexOpenUnitBall n) :
    complexBallHermitian n z 0 = 0 := by
  simp [complexBallHermitian]

/-- Finite-dimensional complex Euclidean coordinate space with the `ℓ²`
inner-product norm from mathlib. -/
abbrev ComplexEuclideanSpace (n : Nat) :=
  EuclideanSpace Complex (Fin n)

/-- The open unit ball in finite-dimensional complex Euclidean space. -/
abbrev ComplexEuclideanOpenUnitBall (n : Nat) :=
  OpenUnitBall (ComplexEuclideanSpace n)

/-- The closed unit ball in finite-dimensional complex Euclidean space. -/
abbrev ComplexEuclideanClosedUnitBall (n : Nat) :=
  ClosedUnitBall (ComplexEuclideanSpace n)

/-- The unit sphere in finite-dimensional complex Euclidean space. -/
abbrev ComplexEuclideanUnitSphere (n : Nat) :=
  UnitSphere (ComplexEuclideanSpace n)

/-- The standard Hermitian pairing on the Euclidean complex ball. -/
noncomputable def complexEuclideanBallHermitian (n : Nat)
    (z w : ComplexEuclideanOpenUnitBall n) : Complex :=
  inner Complex (z : ComplexEuclideanSpace n) (w : ComplexEuclideanSpace n)

/-- The Euclidean complex-ball Hermitian pairing is conjugate symmetric. -/
theorem complexEuclideanBallHermitian_conj_symm (n : Nat)
    (z w : ComplexEuclideanOpenUnitBall n) :
    complexEuclideanBallHermitian n w z =
      star (complexEuclideanBallHermitian n z w) := by
  change inner Complex (w : ComplexEuclideanSpace n) (z : ComplexEuclideanSpace n) =
    star (inner Complex (z : ComplexEuclideanSpace n) (w : ComplexEuclideanSpace n))
  exact (inner_conj_symm (𝕜 := Complex)
    (x := (w : ComplexEuclideanSpace n))
    (y := (z : ComplexEuclideanSpace n))).symm

/-- The Euclidean complex-ball Hermitian pairing is zero on the left at the
ball center. -/
@[simp]
theorem complexEuclideanBallHermitian_zero_left (n : Nat)
    (w : ComplexEuclideanOpenUnitBall n) :
    complexEuclideanBallHermitian n 0 w = 0 := by
  simp [complexEuclideanBallHermitian]

/-- The Euclidean complex-ball Hermitian pairing is zero on the right at the
ball center. -/
@[simp]
theorem complexEuclideanBallHermitian_zero_right (n : Nat)
    (z : ComplexEuclideanOpenUnitBall n) :
    complexEuclideanBallHermitian n z 0 = 0 := by
  simp [complexEuclideanBallHermitian]

/-- The real part of the diagonal Euclidean Hermitian pairing is the squared
Euclidean norm. -/
theorem complexEuclideanBallHermitian_diag_re (n : Nat)
    (z : ComplexEuclideanOpenUnitBall n) :
    Complex.re (complexEuclideanBallHermitian n z z) =
      ‖(z : ComplexEuclideanSpace n)‖ ^ 2 := by
  simpa [complexEuclideanBallHermitian] using
    (inner_self_eq_norm_sq (𝕜 := Complex)
      (x := (z : ComplexEuclideanSpace n)))

/-- The diagonal Euclidean Hermitian pairing is the squared norm, coerced to
the complex scalar field. -/
theorem complexEuclideanBallHermitian_diag_eq_norm_sq (n : Nat)
    (z : ComplexEuclideanOpenUnitBall n) :
    complexEuclideanBallHermitian n z z =
      ((‖(z : ComplexEuclideanSpace n)‖ ^ 2 : ℝ) : Complex) := by
  simp [complexEuclideanBallHermitian, inner_self_eq_norm_sq_to_K]

/-- Points in the Euclidean open unit ball have Hermitian diagonal strictly
less than one. -/
theorem complexEuclideanBallHermitian_diag_re_lt_one (n : Nat)
    (z : ComplexEuclideanOpenUnitBall n) :
    Complex.re (complexEuclideanBallHermitian n z z) < 1 := by
  rw [complexEuclideanBallHermitian_diag_re]
  have hnorm_lt : ‖(z : ComplexEuclideanSpace n)‖ < 1 := z.property
  have hnorm_nonneg : 0 ≤ ‖(z : ComplexEuclideanSpace n)‖ := norm_nonneg _
  have hsq :
      ‖(z : ComplexEuclideanSpace n)‖ * ‖(z : ComplexEuclideanSpace n)‖ < 1 * 1 :=
    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hnorm_lt hnorm_lt.le hnorm_nonneg zero_lt_one
  simpa [pow_two] using hsq

/-- The diagonal denominator `1 - ⟪z,z⟫` has strictly positive real part on the
Euclidean open unit ball. -/
theorem complexEuclideanBall_one_sub_diag_re_pos (n : Nat)
    (z : ComplexEuclideanOpenUnitBall n) :
    0 < Complex.re ((1 : Complex) - complexEuclideanBallHermitian n z z) := by
  have hlt := complexEuclideanBallHermitian_diag_re_lt_one n z
  simpa [Complex.sub_re] using sub_pos.mpr hlt

/-- The diagonal denominator `1 - ⟪z,z⟫` is nonzero on the Euclidean open unit
ball. -/
theorem complexEuclideanBall_one_sub_diag_ne_zero (n : Nat)
    (z : ComplexEuclideanOpenUnitBall n) :
    (1 : Complex) - complexEuclideanBallHermitian n z z ≠ 0 := by
  intro hzero
  have hpos := complexEuclideanBall_one_sub_diag_re_pos n z
  rw [hzero] at hpos
  norm_num at hpos

end Upstream
end Drk
