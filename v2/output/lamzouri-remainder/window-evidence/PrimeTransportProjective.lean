import PrimeTransportCurve
import PrimeTransportWitness
import PrimeTransportRepeat
import PrimeTransportPeriods

/-!
# Quadratic directions and P-256

A pair (a,b) denotes the coefficients of a + b δ, δ² = -3. Only its
projective direction matters. We use the nonsingular affine point group
of Mathlib with its identity at infinity.
-/

noncomputable section
namespace CompactDualSpectrum.Transport
open CompactDualSpectrum.GridComparison
local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- Canonical representatives of the directions in the basis (1, δ). -/
def ray : Option ℚ_[3] → ℚ_[3] × ℚ_[3]
  | none => (1, 0)
  | some z => (z, 1)

theorem ray_separates (x y : Option ℚ_[3]) :
    (ray x).1 * (ray y).2 = (ray x).2 * (ray y).1 → x = y := by
  cases x <;> cases y <;> simp [ray]

theorem ray_injective : Function.Injective ray := by
  intro x y he
  apply ray_separates
  rw [he, mul_comm]

def direction : P256.E.Point → ℚ_[3] × ℚ_[3] := ray ∘ curveCode P256.E

theorem direction_nonzero (P : P256.E.Point) : direction P ≠ 0 := by
  cases P <;> simp [direction, curveCode, ray, Prod.ext_iff]

theorem direction_separates (P Q : P256.E.Point) :
    (direction P).1 * (direction Q).2 = (direction P).2 * (direction Q).1 → P = Q :=
  fun h => curveCode_injective P256.E (ray_separates _ _ h)

theorem direction_injective : Function.Injective direction :=
  ray_injective.comp (curveCode_injective P256.E)

/-- The transported group lives on the image and uses the chosen representatives. -/
abbrev pointLaw := law direction direction_injective

def encode : letI := pointLaw; P256.E.Point ≃+ Set.range direction :=
  transportEquiv direction direction_injective

theorem encoded_law :
    letI := pointLaw
    (∀ P, (encode P).val = direction P) ∧ encode 0 = 0 ∧
    (∀ P Q, encode (P + Q) = encode P + encode Q) ∧
    (∀ P, encode (-P) = -encode P) ∧
    (∀ (k : ℕ) P, encode (k • P) = k • encode P) ∧
    (∀ (k : ℤ) P, encode (k • P) = k • encode P) :=
  p256_law ray ray_injective

variable {A : Type*}

/-- Existence of any separating directions and one matrix, allowing arbitrary
point-dependent rescaling. We even allow a singular matrix in this definition. -/
def AdicModel (f : A → A) : Prop :=
  ∃ (X Y : A → ℚ_[3]) (a b c d : ℚ_[3]),
    (∀ x y, X x * Y y = Y x * X y → x = y) ∧
    ∀ x, ∃ t : ℚ_[3], t ≠ 0 ∧ X (f x) = t*(a*X x + b*Y x) ∧
      Y (f x) = t*(c*X x+d*Y x)

theorem AdicModel.square [Finite A] [Zero A] {f : A → A}
    (model : AdicModel f) (h0 : f 0 = 0) (hne : ∃ x, f x ≠ 0) (x : A) :
    f (f x) = x := by
  obtain ⟨X,Y,a,b,c,d,sep,step⟩ := model
  exact mobius_square_of_nonconstant f h0 X Y sep a b c d hne step x

/-- No group-order premise. Doubling fixes infinity and has a nonzero value.
Its square disagrees with the identity at the public base point. -/
theorem p256_no_adic_double :
    ¬ AdicModel (fun P : P256.E.Point => (2 : ℕ) • P) := by
  letI := finite_curve
  intro model
  have hne : (2 : ℕ) • basePoint ≠ 0 := by
    intro he
    have h := double_x
    rw [he] at h
    contradiction
  have h := model.square (by simp) ⟨basePoint, hne⟩ basePoint
  change (2 : ℕ) • (2 : ℕ) • basePoint = basePoint at h
  rw [← mul_smul] at h
  exact four_ne h

/-- A fixed multiplier in the quadratic algebra is a special case of a matrix. -/
theorem no_quadratic_multiplier
    (X Y : P256.E.Point → ℚ_[3])
    (sep : ∀ P Q, X P * Y Q = Y P * X Q → P = Q)
    (a b : ℚ_[3]) :
    ¬ ∀ P, ∃ t : ℚ_[3], t ≠ 0 ∧
       X ((2 : ℕ) • P) = t*(a*X P - 3*b*Y P) ∧
       Y ((2 : ℕ) • P) = t*(b*X P + a*Y P) := by
  intro H
  apply p256_no_adic_double
  refine ⟨X,Y,a,-(3*b),b,a,sep,?_⟩
  simpa only [neg_mul, sub_eq_add_neg] using H

#print axioms direction_nonzero
#print axioms direction_separates
#print axioms encoded_law
#print axioms p256_no_adic_double
#print axioms no_quadratic_multiplier

end CompactDualSpectrum.Transport
