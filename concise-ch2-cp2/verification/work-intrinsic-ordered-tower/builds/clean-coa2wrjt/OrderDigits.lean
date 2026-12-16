import OrderSqueeze
import OrderSequence
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Mesh
open ClaudeModel ClaudeModel.Fld
variable {F : Type} [Fld F]
open Concise.FieldModel.Escape (den den_step den_pos den_big leftEnd left_step moveDigit move_rule)

theorem interval_sq (fix : ∀ x : F, x†=x) {x : F} (w : Interval x) : Square x := by
  obtain ⟨_,_,p,_,h⟩ := w
  exact nat_ratio fix p h

theorem interval_complement (fix : ∀ x : F, x†=x) {x : F} (w : Interval x) : Square (𝟙 + -x) := by
  obtain ⟨a,b,p,le,h⟩ := w
  apply nat_ratio fix (a:=b-a) p
  apply add_cancel (a:=count F a)
  rw [← count_add,Rational.N.add_sub_of_le le,mulD,mul1,mul_neg,h]
  fring


noncomputable def side (n p : Nat) (x : F) := count F (den (n+1))*x + -count F (4*p) + -(𝟙+𝟙)

noncomputable def chooseDigit (dec : ∀ x : F, Decidable (Square x)) (v : Nat → F) (n p : Nat) : Nat :=
  moveDigit (dec (side n p (v n)))

theorem digit_rule (dec : ∀ x : F, Decidable (Square x)) (v : Nat → F) (n p : Nat) :
    (Square (side n p (v n)) ∧ chooseDigit dec v n p = 0) ∨
    (¬ Square (side n p (v n)) ∧ chooseDigit dec v n p = 3) :=
  move_rule (dec (side n p (v n)))

theorem digit_cap (dec : ∀ x : F, Decidable (Square x)) (v : Nat → F) (n p : Nat) :
    chooseDigit dec v n p ≤ 3 := by
  rcases digit_rule dec v n p with ⟨_,e⟩|⟨_,e⟩
  · rw [e]; exact Nat.zero_le _
  rw [e]; exact Nat.le_refl _

theorem apart_step (fix : ∀ x : F, x†=x) (x u c y : F) (d : Nat)
    (test : (Square (c*x + -y + -(𝟙+𝟙)) ∧ d=0) ∨ (¬ Square (c*x + -y + -(𝟙+𝟙)) ∧ d=3))
    (window : Interval (c * u + -(y + count F d)))
    (low : Square (𝟙 + c * (x + -u)) ∧ 𝟙 + c * (x + -u) ≠ 𝟘)
    (high : Square (𝟙 + -(c * (x + -u))) ∧ 𝟙 + -(c * (x + -u)) ≠ 𝟘) : False := by
  rcases test with ⟨h,rfl⟩|⟨h,rfl⟩
  · rw [show count F 0 = 𝟘 from rfl] at window
    obtain ⟨s,nz⟩ := strict_add fix high (interval_complement fix window)
    apply nz
    refine sq_cancel fix s h ?_
    fring
  rw [show count F 3 = 𝟙+𝟙+𝟙 by
    change ((𝟘 : F)+𝟙)+𝟙+𝟙 = _
    rw [zero_add]] at window
  apply h
  have t := sq_add fix low.1 (interval_sq fix window)
  rw [show 𝟙 + c * (x + -u) + (c*u + -(y+(𝟙+𝟙+𝟙))) = c*x + -y + -(𝟙+𝟙) by fring] at t
  exact t

/- One digit excludes one listed scalar. Only the square decision on
   the ground field is used to choose the digit. -/
theorem avoid (fix : ∀ x : F, x†=x) (dec : ∀ x : F, Decidable (Square x))
    (v : Nat → F) (n : Nat)
    {m : Nat} (later : n+1 ≤ m) (large : 4*(den (n+1)*den (n+1)) < m+1)
    {y : F} (ys : Square y)
    (h : (v n + -sample F (chooseDigit dec v) m)*(v n + -sample F (chooseDigit dec v) m) + y =
      (𝟙+𝟙+𝟙+𝟙) * Fld.inv (count F (m+1))) : False := by
  have t := nested fix (chooseDigit dec v) (digit_cap dec v) later
  unfold offset at t
  rw [left_step,count_add] at t
  obtain ⟨low,high⟩ := squeeze fix large ys h
  exact apart_step fix (v n) (sample F (chooseDigit dec v) m) (count F (den (n+1)))
    (count F (4*leftEnd (chooseDigit dec v) n)) _ (digit_rule dec v n _) t low high

#print axioms avoid
#print axioms chooseDigit
end Concise.FieldModel.Mesh
