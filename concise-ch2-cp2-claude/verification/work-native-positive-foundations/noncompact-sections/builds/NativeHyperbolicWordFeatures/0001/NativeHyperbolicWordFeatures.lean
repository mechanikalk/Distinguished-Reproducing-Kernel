import NativeGaussianScalarAlgebra
import NativeDatumKernelDomain

/-! Explicit finite tensor features for powers of the exact native overlap.
Binary words retain repeated commuting monomials; no minimal-rank claim is made.
All summation and positive-form laws below are derived by finite recursion. -/
set_option genInjectivity false
namespace Concise.NativeHyperbolicWordFeatures
open NativeGaussianRational (Scalar ofRat norm)
open NativeGaussianScalarAlgebra (star star_add star_mul star_one)
open NativeDatumPointGeometry (Point)
open NativeDatumKernelDomain (overlap)

def Word : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Word n

def sumWord : (n : Nat) → (Word n → Scalar) → Scalar
  | 0, f => f ()
  | n+1, f => sumWord n (fun w => f (false,w)) + sumWord n (fun w => f (true,w))

def ratSumWord : (n : Nat) → (Word n → Rat) → Rat
  | 0, f => f ()
  | n+1, f => ratSumWord n (fun w => f (false,w)) + ratSumWord n (fun w => f (true,w))

def monomial : (n : Nat) → Point → Word n → Scalar
  | 0, _, _ => 1
  | n+1, z, (b,w) => (if b then z.2 else z.1) * monomial n z w

theorem sumWord_add (n : Nat) (f g : Word n → Scalar) :
    sumWord n (fun w => f w + g w) = sumWord n f + sumWord n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumWord, ih]; grind

theorem sumWord_scale (n : Nat) (a : Scalar) (f : Word n → Scalar) :
    sumWord n (fun w => a * f w) = a * sumWord n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumWord, ih]; grind

theorem sumWord_zero (n : Nat) : sumWord n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumWord, ih]; grind

theorem sumWord_star (n : Nat) (f : Word n → Scalar) :
    sumWord n (fun w => star (f w)) = star (sumWord n f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumWord, ih, star_add]

theorem sumWord_ofRat (n : Nat) (f : Word n → Rat) :
    sumWord n (fun w => ofRat (f w)) = ofRat (ratSumWord n f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumWord, ratSumWord, ih, NativeGaussianRational.ofRat_add]

theorem ratSumWord_nonnegative (n : Nat) (f : Word n → Rat) (h : ∀ w, 0 ≤ f w) :
    0 ≤ ratSumWord n f := by
  induction n with
  | zero => exact h ()
  | succ n ih => exact Rat.add_nonneg (ih _ (fun w => h (false,w))) (ih _ (fun w => h (true,w)))

theorem ratSumWord_zero (n : Nat) (f : Word n → Rat) (h : ∀ w, 0 ≤ f w)
    (hz : ratSumWord n f = 0) : ∀ w, f w = 0 := by
  induction n with
  | zero => intro w; cases w; exact hz
  | succ n ih =>
    have hf := ratSumWord_nonnegative n (fun w => f (false,w)) (fun w => h (false,w))
    have ht := ratSumWord_nonnegative n (fun w => f (true,w)) (fun w => h (true,w))
    change ratSumWord n (fun w => f (false,w)) + ratSumWord n (fun w => f (true,w)) = 0 at hz
    have hf0 : ratSumWord n (fun w => f (false,w)) = 0 := by grind
    have ht0 : ratSumWord n (fun w => f (true,w)) = 0 := by grind
    intro (b,w)
    cases b
    · exact ih _ (fun w => h (false,w)) hf0 w
    · exact ih _ (fun w => h (true,w)) ht0 w

theorem tensor_gram (n : Nat) (z w : Point) :
    sumWord n (fun a => monomial n z a * star (monomial n w a)) = overlap z w ^ n := by
  induction n with
  | zero => simp only [sumWord, monomial, star_one]; grind
  | succ n ih =>
    simp only [sumWord, monomial, Bool.false_eq_true, if_false, if_true, star_mul]
    have h (a b : Scalar) :
        sumWord n (fun u => (a * monomial n z u) * (star b * star (monomial n w u))) =
          (a * star b) * sumWord n (fun u => monomial n z u * star (monomial n w u)) := by
      rw [← sumWord_scale]
      congr 1
      funext u
      grind
    rw [h, h, ih]
    change (z.1 * star w.1) * overlap z w ^ n + (z.2 * star w.2) * overlap z w ^ n = _
    have ho : overlap z w = z.1 * star w.1 + z.2 * star w.2 := rfl
    grind

def pairing (n : Nat) (c d : Word n → Scalar) : Scalar :=
  sumWord n (fun w => star (c w) * d w)

def energy (n : Nat) (c : Word n → Scalar) : Rat := ratSumWord n (fun w => norm (c w))

theorem pairing_energy (n : Nat) (c : Word n → Scalar) : pairing n c c = ofRat (energy n c) := by
  unfold pairing energy
  rw [show (fun w => star (c w) * c w) = (fun w => ofRat (norm (c w))) from
    funext (fun w => NativeGaussianRational.star_mul_self (c w))]
  exact sumWord_ofRat n _

theorem energy_nonnegative (n : Nat) (c : Word n → Scalar) : 0 ≤ energy n c :=
  ratSumWord_nonnegative n _ (fun w => NativeGaussianRational.norm_nonneg (c w))

theorem energy_zero (n : Nat) (c : Word n → Scalar) (h : energy n c = 0) : c = fun _ => 0 := by
  funext w
  apply (NativeGaussianRational.norm_eq_zero_iff (c w)).mp
  exact ratSumWord_zero n _ (fun w => NativeGaussianRational.norm_nonneg (c w)) h w

end Concise.NativeHyperbolicWordFeatures
