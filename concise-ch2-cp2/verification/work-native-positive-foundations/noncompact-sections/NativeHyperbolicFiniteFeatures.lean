import NativeHyperbolicWordFeatures
import NativeHyperbolicSeries

/-! Positive finite features for the exact inverse-cubic partial sums. The
coefficients are the proved positive rational numbers (n+1)(n+2)/2. Binary-word
features are redundant; positivity here is on explicit coefficient vectors.
No completion, convergence, or minimal-rank premise is used or asserted. -/
set_option genInjectivity false
namespace Concise.NativeHyperbolicFiniteFeatures
open NativeGaussianRational (Scalar ofRat)
open NativeGaussianScalarAlgebra (star star_add star_mul star_involutive)
open NativeDatumPointGeometry (Point)
open NativeDatumKernelDomain (overlap)
open NativeHyperbolicWordFeatures (Word sumWord monomial)
open NativeHyperbolicSeries (coefficient coefficientRat partialSum)

def Coefficients : Nat → Type
  | 0 => Unit
  | n+1 => Coefficients n × (Word n → Scalar)

def zero : (n : Nat) → Coefficients n
  | 0 => ()
  | n+1 => (zero n, fun _ => 0)

def add : (n : Nat) → Coefficients n → Coefficients n → Coefficients n
  | 0, _, _ => ()
  | n+1, c, d => (add n c.1 d.1, fun w => c.2 w + d.2 w)

def scale : (n : Nat) → Scalar → Coefficients n → Coefficients n
  | 0, _, _ => ()
  | n+1, a, c => (scale n a c.1, fun w => a * c.2 w)

def coherent : (n : Nat) → Point → Coefficients n
  | 0, _ => ()
  | n+1, z => (coherent n z, fun w => star (monomial n z w))

def pairing : (n : Nat) → Coefficients n → Coefficients n → Scalar
  | 0, _, _ => 0
  | n+1, c, d => pairing n c.1 d.1 + coefficient n * NativeHyperbolicWordFeatures.pairing n c.2 d.2

def synthesis : (n : Nat) → Coefficients n → Point → Scalar
  | 0, _, _ => 0
  | n+1, c, z => synthesis n c.1 z + coefficient n * sumWord n (fun w => c.2 w * monomial n z w)

def energy : (n : Nat) → Coefficients n → Rat
  | 0, _ => 0
  | n+1, c => energy n c.1 + coefficientRat n * NativeHyperbolicWordFeatures.energy n c.2

theorem coefficient_star (n : Nat) : star (coefficient n) = coefficient n :=
  NativeGaussianRational.star_ofRat _

theorem pairing_energy (n : Nat) (c : Coefficients n) : pairing n c c = ofRat (energy n c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairing, energy, ih, NativeHyperbolicWordFeatures.pairing_energy,
      coefficient, NativeGaussianRational.ofRat_add, NativeGaussianRational.ofRat_mul]

theorem energy_nonnegative (n : Nat) (c : Coefficients n) : 0 ≤ energy n c := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have h := NativeHyperbolicSeries.coefficientRat_positive n
    exact Rat.add_nonneg (ih c.1) (Rat.mul_nonneg (Rat.le_of_lt h)
      (NativeHyperbolicWordFeatures.energy_nonnegative n c.2))

theorem energy_zero (n : Nat) (c : Coefficients n) (h : energy n c = 0) : c = zero n := by
  induction n with
  | zero => cases c; rfl
  | succ n ih =>
    have hc := NativeHyperbolicSeries.coefficientRat_positive n
    have h1 := energy_nonnegative n c.1
    have h2 := NativeHyperbolicWordFeatures.energy_nonnegative n c.2
    have hp := Rat.mul_nonneg (Rat.le_of_lt hc) h2
    change energy n c.1 + coefficientRat n * NativeHyperbolicWordFeatures.energy n c.2 = 0 at h
    have hz1 : energy n c.1 = 0 := by grind
    have hz2 : NativeHyperbolicWordFeatures.energy n c.2 = 0 := by grind
    exact Prod.ext (ih c.1 hz1) (NativeHyperbolicWordFeatures.energy_zero n c.2 hz2)

theorem positive_definite (n : Nat) (c : Coefficients n) (h : pairing n c c = 0) : c = zero n := by
  apply energy_zero n c
  rw [pairing_energy] at h
  exact congrArg Scalar.re h

theorem reproducing (n : Nat) (z : Point) (c : Coefficients n) :
    pairing n (coherent n z) c = synthesis n c z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairing, coherent, synthesis, ih, NativeHyperbolicWordFeatures.pairing,
      star_involutive]
    congr 2
    congr 1
    funext w
    grind

theorem kernel_gram (n : Nat) (z w : Point) :
    pairing n (coherent n z) (coherent n w) = partialSum n (overlap z w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairing, coherent, partialSum, ih, NativeHyperbolicWordFeatures.pairing,
      star_involutive, NativeHyperbolicWordFeatures.tensor_gram]

theorem pairing_zero_left (n : Nat) (c : Coefficients n) : pairing n (zero n) c = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairing, zero, ih, NativeHyperbolicWordFeatures.pairing, NativeGaussianScalarAlgebra.star_zero]
    have h : (fun w => (0 : Scalar) * c.2 w) = (fun _ => 0) := by funext w; grind
    rw [h, NativeHyperbolicWordFeatures.sumWord_zero]
    grind

theorem pairing_add_left (n : Nat) (a b c : Coefficients n) :
    pairing n (add n a b) c = pairing n a c + pairing n b c := by
  induction n with
  | zero => change (0 : Scalar) = 0 + 0; grind
  | succ n ih =>
    simp only [pairing, add, ih, NativeHyperbolicWordFeatures.pairing, star_add]
    have h : (fun w => (star (a.2 w) + star (b.2 w)) * c.2 w) =
        (fun w => star (a.2 w) * c.2 w + star (b.2 w) * c.2 w) := by funext w; grind
    rw [h, NativeHyperbolicWordFeatures.sumWord_add]
    grind

theorem pairing_scale_left (n : Nat) (a : Scalar) (b c : Coefficients n) :
    pairing n (scale n a b) c = star a * pairing n b c := by
  induction n with
  | zero => change (0 : Scalar) = star a * 0; grind
  | succ n ih =>
    simp only [pairing, scale, ih, NativeHyperbolicWordFeatures.pairing, star_mul]
    have h : (fun w => (star a * star (b.2 w)) * c.2 w) =
        (fun w => star a * (star (b.2 w) * c.2 w)) := by funext w; grind
    rw [h, NativeHyperbolicWordFeatures.sumWord_scale]
    grind

theorem pairing_hermitian (n : Nat) (a b : Coefficients n) : star (pairing n a b) = pairing n b a := by
  induction n with
  | zero => exact NativeGaussianScalarAlgebra.star_zero
  | succ n ih =>
    simp only [pairing, star_add, star_mul, coefficient_star, ih,
      NativeHyperbolicWordFeatures.pairing, ← NativeHyperbolicWordFeatures.sumWord_star,
      star_mul, star_involutive]
    congr 2
    congr 1
    funext w
    grind

end Concise.NativeHyperbolicFiniteFeatures
