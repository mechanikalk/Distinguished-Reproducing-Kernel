import Concise.ProjectiveArithmetic

/-!
Scratch development: reciprocal and division from the existing calibrated
projective join/meet construction. The data of the operations is incidence
syntax, not scalar inverse or division. Complex arithmetic is retained in the
underlying carrier and in correctness proofs. The construction uses the full
projective extension; it is not a construction internal to the open CH² ball.
-/

noncomputable section
namespace Concise.ProjectiveReciprocalDraft

open Matrix
open ProjectiveArithmetic ProjectiveArithmetic.Construction

/-- The negative diagonal direction at affine infinity is constructed from the frame units. -/
def negativeDiagonal : Construction .point := .meet infinity (.join I U)

def verticalUnit : Construction .line := .join I Y

def reciprocalPivot (p : Construction .point) : Construction .point :=
  .meet (.join O (raise p)) verticalUnit

def reciprocalOrdinate (p : Construction .point) : Construction .point :=
  .meet (.join (reciprocalPivot p) X) yAxis

/-- No scalar arithmetic occurs in the incidence recipe. At zero its output is
the point at infinity, so finite reciprocal subsequently requires nonzero input. -/
def reciprocalRecipe (p : Construction .point) : Construction .point :=
  .meet (.join (reciprocalOrdinate p) negativeDiagonal) xAxis

def reciprocalConstruction : Construction .point := reciprocalRecipe A

theorem negativeDiagonal_coordinates (a b : ℂ) :
    eval (coordinates a b) negativeDiagonal = ![0, 1, -1] := by
  simp [negativeDiagonal, infinity, I, U, xAxis, yAxis,
    O, X, Y, S, eval, coordinates, frame, cross_apply]

theorem reciprocalPivot_coordinates (a b : ℂ) :
    eval (coordinates a b) (reciprocalPivot A) = ![a, a, 1] := by
  simp [reciprocalPivot, verticalUnit, raise, upper, I, U, xAxis, yAxis,
    O, X, Y, S, A, eval, coordinates, frame, numberPoint, cross_apply]

theorem reciprocalOrdinate_coordinates (a b : ℂ) :
    eval (coordinates a b) (reciprocalOrdinate A) = ![a, 0, 1] := by
  simp [reciprocalOrdinate, reciprocalPivot, verticalUnit, raise, upper,
    I, U, xAxis, yAxis, O, X, Y, S, A,
    eval, coordinates, frame, numberPoint, cross_apply]

theorem reciprocal_coordinates (a b : ℂ) :
    eval (coordinates a b) reciprocalConstruction = ![a, 1, 0] := by
  simp [reciprocalConstruction, reciprocalRecipe, reciprocalOrdinate,
    reciprocalPivot, verticalUnit, negativeDiagonal, raise, upper,
    I, U, xAxis, yAxis, infinity, O, X, Y, S, A,
    eval, coordinates, frame, numberPoint, cross_apply]

/-- Every intermediate is nonzero, including for input zero. The affine-domain
restriction belongs to the output's finiteness, not to incidence definedness. -/
theorem reciprocal_valid (a b : ℂ) :
    Valid (coordinates a b) reciprocalConstruction := by
  simp [reciprocalConstruction, reciprocalRecipe, reciprocalOrdinate,
    reciprocalPivot, verticalUnit, negativeDiagonal, raise, upper,
    I, U, xAxis, yAxis, infinity, O, X, Y, S, A,
    Valid, eval, coordinates, frame, numberPoint, cross_apply,
    Matrix.cons_eq_zero_iff]

theorem reciprocal_zero_infinity (b : ℂ) :
    eval (coordinates 0 b) reciprocalConstruction = eval (coordinates 0 b) X := by
  rw [reciprocal_coordinates]
  rfl

theorem reciprocal_normalized {a : ℂ} (ha : a ≠ 0) :
    Equivalent (numberPoint a⁻¹) ![a, 1, 0] := by
  refine ⟨a, ha, ?_⟩
  ext i
  fin_cases i <;> simp [numberPoint, Pi.smul_apply, smul_eq_mul, ha]

/-- All finite representatives, with arbitrary nonzero homogeneous scale. -/
theorem reciprocal_representatives (p q : Number) (hp : readout p ≠ 0) :
    Equivalent (numberPoint (readout p)⁻¹)
      (eval (frame p.val q.val) reciprocalConstruction) := by
  apply equivalent_trans (reciprocal_normalized hp)
  rw [← reciprocal_coordinates (readout p) (readout q)]
  exact eval_equivalent (frame_equivalent (number_equivalent p) (number_equivalent q)) _

theorem reciprocal_representatives_valid (p q : Number) :
    Valid (frame p.val q.val) reciprocalConstruction :=
  valid_representatives p q _ (reciprocal_valid _ _)

theorem reciprocal_finite (p : Number) (hp : readout p ≠ 0) :
    eval (frame p.val p.val) reciprocalConstruction 0 ≠ 0 ∧
      eval (frame p.val p.val) reciprocalConstruction 2 = 0 :=
  finite_of_equivalent (reciprocal_representatives p p hp)

/-- The representative is computed only by the incidence AST. -/
def reciprocal (p : Number) (hp : readout p ≠ 0) : Number :=
  ⟨eval (frame p.val p.val) reciprocalConstruction, reciprocal_finite p hp⟩

theorem reciprocal_readout (p : Number) (hp : readout p ≠ 0) :
    readout (reciprocal p hp) = (readout p)⁻¹ :=
  readout_of_equivalent (reciprocal_representatives p p hp)

theorem reciprocal_output_finite_iff (p q : Number) :
    (eval (frame p.val q.val) reciprocalConstruction 0 ≠ 0 ∧
      eval (frame p.val q.val) reciprocalConstruction 2 = 0) ↔ readout p ≠ 0 := by
  have he := eval_equivalent
    (frame_equivalent (number_equivalent p) (number_equivalent q)) reciprocalConstruction
  change Equivalent (eval (coordinates (readout p) (readout q)) reciprocalConstruction)
    (eval (frame p.val q.val) reciprocalConstruction) at he
  rw [reciprocal_coordinates] at he
  obtain ⟨c, hc, he⟩ := he
  rw [he]
  simp [Pi.smul_apply, smul_eq_mul, hc]

theorem reciprocal_nonzero (p : Number) (hp : readout p ≠ 0) :
    readout (reciprocal p hp) ≠ 0 := by
  rw [reciprocal_readout]
  exact inv_ne_zero hp

theorem reciprocal_respects (p q : Number) (hp : readout p ≠ 0)
    (hq : readout q ≠ 0) (he : Equivalent p.val q.val) :
    Equivalent (reciprocal p hp).val (reciprocal q hq).val := by
  apply (equivalent_iff_readout _ _).mpr
  rw [reciprocal_readout, reciprocal_readout, (equivalent_iff_readout _ _).mp he]

theorem reciprocal_involutive (p : Number) (hp : readout p ≠ 0) :
    Equivalent (reciprocal (reciprocal p hp) (reciprocal_nonzero p hp)).val p.val := by
  apply (equivalent_iff_readout _ _).mpr
  simp only [reciprocal_readout, inv_inv]

theorem reciprocal_mul (p : Number) (hp : readout p ≠ 0) :
    Equivalent (mul (reciprocal p hp) p).val unit.val := by
  apply (equivalent_iff_readout _ _).mpr
  simp [mul_readout, reciprocal_readout, unit_readout, hp]

theorem mul_reciprocal (p : Number) (hp : readout p ≠ 0) :
    Equivalent (mul p (reciprocal p hp)).val unit.val := by
  apply (equivalent_iff_readout _ _).mpr
  simp [mul_readout, reciprocal_readout, unit_readout, hp]

/-- Division is the substitution of the reciprocal AST into the existing
multiplication AST, so even its combined data is only joins and meets. -/
def divisionConstruction : Construction .point := mulRecipe A (reciprocalRecipe B)

theorem division_coordinates (a b : ℂ) :
    eval (coordinates a b) divisionConstruction = ![b, a, 0] := by
  simp [divisionConstruction, mulRecipe, reciprocalRecipe, reciprocalOrdinate,
    reciprocalPivot, verticalUnit, negativeDiagonal, raise, upper,
    I, U, xAxis, yAxis, infinity, O, X, Y, S, A, B,
    eval, coordinates, frame, numberPoint, cross_apply]

theorem division_valid (a b : ℂ) (hb : b ≠ 0) :
    Valid (coordinates a b) divisionConstruction := by
  simp [divisionConstruction, mulRecipe, reciprocalRecipe, reciprocalOrdinate,
    reciprocalPivot, verticalUnit, negativeDiagonal, raise, upper,
    I, U, xAxis, yAxis, infinity, O, X, Y, S, A, B,
    Valid, eval, coordinates, frame, numberPoint, cross_apply,
    Matrix.cons_eq_zero_iff, hb]

theorem division_normalized (a : ℂ) {b : ℂ} (hb : b ≠ 0) :
    Equivalent (numberPoint (a / b)) ![b, a, 0] := by
  refine ⟨b, hb, ?_⟩
  ext i
  fin_cases i <;> simp [numberPoint, Pi.smul_apply, smul_eq_mul, mul_div_cancel₀, hb]

theorem division_representatives (p q : Number) (hq : readout q ≠ 0) :
    Equivalent (numberPoint (readout p / readout q))
      (eval (frame p.val q.val) divisionConstruction) := by
  apply equivalent_trans (division_normalized (readout p) hq)
  rw [← division_coordinates (readout p) (readout q)]
  exact eval_equivalent (frame_equivalent (number_equivalent p) (number_equivalent q)) _

theorem division_representatives_valid (p q : Number) (hq : readout q ≠ 0) :
    Valid (frame p.val q.val) divisionConstruction :=
  valid_representatives p q _ (division_valid _ _ hq)

theorem division_finite (p q : Number) (hq : readout q ≠ 0) :
    eval (frame p.val q.val) divisionConstruction 0 ≠ 0 ∧
      eval (frame p.val q.val) divisionConstruction 2 = 0 :=
  finite_of_equivalent (division_representatives p q hq)

def division (p q : Number) (hq : readout q ≠ 0) : Number :=
  ⟨eval (frame p.val q.val) divisionConstruction, division_finite p q hq⟩

theorem division_readout (p q : Number) (hq : readout q ≠ 0) :
    readout (division p q hq) = readout p / readout q :=
  readout_of_equivalent (division_representatives p q hq)

theorem division_eq_mul_reciprocal (p q : Number) (hq : readout q ≠ 0) :
    Equivalent (division p q hq).val (mul p (reciprocal q hq)).val := by
  apply (equivalent_iff_readout _ _).mpr
  simp only [division_readout, mul_readout, reciprocal_readout, div_eq_mul_inv]

theorem division_respects (p p' q q' : Number) (hq : readout q ≠ 0)
    (hq' : readout q' ≠ 0) (hp : Equivalent p.val p'.val) (heq : Equivalent q.val q'.val) :
    Equivalent (division p q hq).val (division p' q' hq').val := by
  apply (equivalent_iff_readout _ _).mpr
  simp only [division_readout, (equivalent_iff_readout _ _).mp hp,
    (equivalent_iff_readout _ _).mp heq]

theorem division_mul_cancel (p q : Number) (hq : readout q ≠ 0) :
    Equivalent (mul (division p q hq) q).val p.val := by
  apply (equivalent_iff_readout _ _).mpr
  simp [mul_readout, division_readout, hq]

theorem mul_division_cancel (p q : Number) (hq : readout q ≠ 0) :
    Equivalent (division (mul p q) q hq).val p.val := by
  apply (equivalent_iff_readout _ _).mpr
  simp [division_readout, mul_readout, hq]

theorem scaled_denominator_nonzero (s q : Number)
    (hs : readout s ≠ 0) (hq : readout q ≠ 0) : readout (mul s q) ≠ 0 := by
  rw [mul_readout]
  exact mul_ne_zero hs hq

theorem division_common_factor_cancel (s p q : Number)
    (hs : readout s ≠ 0) (hq : readout q ≠ 0) :
    Equivalent
      (division (mul s p) (mul s q) (scaled_denominator_nonzero s q hs hq)).val
      (division p q hq).val := by
  apply (equivalent_iff_readout _ _).mpr
  simp only [division_readout, mul_readout]
  field_simp

end Concise.ProjectiveReciprocalDraft
