import BalanceGram

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionPower
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast SectionGram
variable {F : Type} [Fld F]

noncomputable section

/-- Count single applications of the projector sum. -/
def stepIter (q : F) (n : Nat) (v : Pt F) : Pt F :=
  Nat.rec (motive := fun _ => Pt F) v (fun _ w => stepSum q w) n

/-- Coefficients of I and the shift in successive squares of the sum. -/
def coeffs (q : F) : Nat → Pt F :=
  Nat.rec (motive := fun _ => Pt F) (𝟙,𝟙)
    (fun _ w => (w.1*w.1 + q*(w.2*w.2), w.1*w.2 + w.1*w.2))

end

theorem coeffs_start (q : F) : coeffs q 0 = (𝟙,𝟙) := rfl

theorem coeffs_next (q : F) (n : Nat) :
    coeffs q (n+1) =
      ((coeffs q n).1 * (coeffs q n).1 + q*((coeffs q n).2*(coeffs q n).2),
       (coeffs q n).1 * (coeffs q n).2 + (coeffs q n).1 * (coeffs q n).2) := rfl

theorem stepIter_add (q : F) (m n : Nat) (v : Pt F) :
    stepIter q (m+n) v = stepIter q n (stepIter q m v) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (stepSum q) ih

/-- The number of applications doubles at every stage. The full
    coefficient matrix is obtained on every vector before taking ratios. -/
theorem section_power (q : F) (n : Nat) (v : Pt F) :
    stepIter q (2^n) v =
      ((coeffs q n).1*v.1 + (coeffs q n).2*v.2,
       q*(coeffs q n).2*v.1 + (coeffs q n).1*v.2) := by
  induction n generalizing v with
  | zero =>
    change stepSum q v = (𝟙*v.1 + 𝟙*v.2, q*𝟙*v.1 + 𝟙*v.2)
    rw [mul1,one_mul,one_mul]
    rfl
  | succ n ih =>
    have twice : (2:Nat)^(n+1) = 2^n + 2^n := by
      change (0 + 2^n) + 2^n = _
      rw [Nat.zero_add]
    rw [twice,stepIter_add,ih,ih,coeffs_next]
    dsimp only
    apply pair_eq <;> xring

theorem section_columns (q : F) (n : Nat) :
    stepIter q (2^n) pe = ((coeffs q n).1, q*(coeffs q n).2) ∧
    stepIter q (2^n) pf = ((coeffs q n).2, (coeffs q n).1) := by
  rw [section_power,section_power]
  constructor <;> apply pair_eq <;> dsimp only [pe,pf] <;> xring

#print axioms stepIter
#print axioms coeffs
#print axioms coeffs_start
#print axioms coeffs_next
#print axioms stepIter_add
#print axioms section_power
#print axioms section_columns
end Concise.FieldModel.SectionPower
