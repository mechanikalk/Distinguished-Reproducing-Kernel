import PrimeDirectField
import PrimePlaneKernel

/-!
# Closure of finite compact-kernel expressions

The two input values may be arbitrary Gaussian rationals. The operations
below include conjugation, harmonics and the project's compact kernel.
All inverses use Lean's total field operation, including the value zero
at zero. Closure alone makes no claim about avoiding poles.
-/

noncomputable section
namespace CompactDualSpectrum.Direct

open CompactDualSpectrum.PrimeChart

/-- The normalized compact kernel preserves the Gaussian rational field. -/
theorem normalizedCompactKernel_mem {a b c d : ℂ}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K) :
    normalizedCompactKernel (a, b) (c, d) ∈ K :=
  K.inv_mem (K.pow_mem (K.add_mem K.one_mem
    (K.add_mem (K.mul_mem ha (star_mem hc)) (K.mul_mem hb (star_mem hd)))) 3)

/-- Specialization to the quadratic chart and its fixed probe. -/
theorem quadraticResponse_mem {z : ℂ} (hz : z ∈ K) : Plane.quadraticResponse z ∈ K :=
  normalizedCompactKernel_mem hz (K.pow_mem hz 2) K.one_mem K.one_mem

/-- Finite expressions with two inputs and arbitrary natural exponents. -/
inductive Expr where
  | rat (q : ℚ)
  | imag
  | left
  | right
  | neg (a : Expr)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | inv (a : Expr)
  | div (a b : Expr)
  | conj (a : Expr)
  | pow (a : Expr) (n : ℕ)
  | kernel (a b c d : Expr)

namespace Expr

/-- Evaluate the expression at a pair of complex values. -/
def eval (e : Expr) (x y : ℂ) : ℂ :=
  match e with
  | .rat q => q
  | .imag => Complex.I
  | .left => x
  | .right => y
  | .neg a => -a.eval x y
  | .add a b => a.eval x y + b.eval x y
  | .sub a b => a.eval x y - b.eval x y
  | .mul a b => a.eval x y * b.eval x y
  | .inv a => (a.eval x y)⁻¹
  | .div a b => a.eval x y / b.eval x y
  | .conj a => star (a.eval x y)
  | .pow a n => (a.eval x y)^n
  | .kernel a b c d =>
    normalizedCompactKernel (a.eval x y, b.eval x y) (c.eval x y, d.eval x y)

/-- Structural closure under all expression constructors. -/
theorem eval_mem (e : Expr) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) :
    e.eval x y ∈ K := by
  induction e with
  | rat q => simp [eval]
  | imag => simpa [eval] using gauss_mem 0 1
  | left => exact hx
  | right => exact hy
  | neg _ ha => exact K.neg_mem ha
  | add _ _ ha hb => exact K.add_mem ha hb
  | sub _ _ ha hb => exact K.sub_mem ha hb
  | mul _ _ ha hb => exact K.mul_mem ha hb
  | inv _ ha => exact K.inv_mem ha
  | div _ _ ha hb => exact K.div_mem ha hb
  | conj _ ha => exact star_mem ha
  | pow _ n ha => exact K.pow_mem ha n
  | kernel _ _ _ _ ha hb hc hd => exact normalizedCompactKernel_mem ha hb hc hd

/-- Natural-number inputs are a special case of the same field closure. -/
theorem eval_nat_mem (e : Expr) (x y : ℕ) : e.eval x y ∈ K :=
  e.eval_mem (by simp) (by simp)

/-- At each stage a prescribed pair of expressions acts on the preceding pair. -/
def evolve (steps : ℕ → Expr × Expr) (x y : ℂ) : ℕ → ℂ × ℂ
  | 0 => (x, y)
  | n+1 =>
    let p := evolve steps x y n
    ((steps n).1.eval p.1 p.2, (steps n).2.eval p.1 p.2)

/-- Any finite number of stages, with different expressions at each stage,
preserves both Gaussian rational coordinates. -/
theorem evolve_mem (steps : ℕ → Expr × Expr) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K)
    (n : ℕ) : (evolve steps x y n).1 ∈ K ∧ (evolve steps x y n).2 ∈ K := by
  induction n with
  | zero => exact ⟨hx, hy⟩
  | succ n ih =>
    exact ⟨(steps n).1.eval_mem ih.1 ih.2, (steps n).2.eval_mem ih.1 ih.2⟩

end Expr

#print axioms normalizedCompactKernel_mem
#print axioms quadraticResponse_mem
#print axioms Expr.eval_mem
#print axioms Expr.eval_nat_mem
#print axioms Expr.evolve_mem

end CompactDualSpectrum.Direct
