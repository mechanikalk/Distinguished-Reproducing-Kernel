import OrderWindow

/- Use the same digit indices as the earlier diagonal construction.
   Interval arithmetic works over any self-adjoint ground field. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Mesh
open ClaudeModel ClaudeModel.Fld
variable {F : Type} [Fld F]
open Concise.FieldModel.Escape (den den_step den_pos den_big leftEnd left_step moveDigit move_rule)

theorem pos_den (fix : ∀ x : F, x†=x) {n : Nat} (p : 0<n) : count F n ≠ 𝟘 := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ p).elim
  | succ k => exact count_ne fix k

noncomputable def sample (F : Type) [Fld F] (pick : Nat → Nat → Nat) (n : Nat) : F :=
  Fld.inv (count F (den n)) * count F (leftEnd pick n)

theorem sample_num (fix : ∀ x : F, x†=x) (pick : Nat → Nat → Nat) (n : Nat) :
    count F (den n)*sample F pick n = count F (leftEnd pick n) := by
  unfold sample
  rw [← mulA,mulI (pos_den fix (den_pos n)),one_mul]

noncomputable def offset (pick : Nat → Nat → Nat) (n : Nat) (x : F) :=
  count F (den n) * x + -count F (leftEnd pick n)

theorem nested_step (pick : Nat → Nat → Nat) (n : Nat) (x : F) :
    count F 4 * offset pick n x = count F (pick n (leftEnd pick n)) + offset pick (n+1) x := by
  unfold offset
  rw [den_step,left_step,count_add,count_mul,count_mul]
  fring

theorem nested (fix : ∀ x : F, x†=x) (pick : Nat → Nat → Nat) (cap : ∀ n a, pick n a ≤ 3)
    {n r : Nat} (le : n ≤ r) : Interval (offset pick n (sample F pick r)) := by
  have inside (j k : Nat) : Interval (offset pick j (sample F pick (j+k))) := by
    induction k generalizing j with
    | zero =>
      unfold offset
      rw [Nat.add_zero, sample_num fix,addN]
      exact interval_zero
    | succ k ih =>
      rw [show j+k.succ=j.succ+k from (Nat.succ_add j k).symm]
      exact interval_step (ih (j+1)) (cap j _) (nested_step pick j _)
  have h := inside n (r-n)
  rw [Rational.N.add_sub_of_le le] at h
  exact h

theorem speed_arithmetic {d n a b : Nat} {x : F}
    (lim : n+1 < d) (pos : 0<b) (le : a≤b)
    (h : count F (b*d) * x = count F a) :
    ∃ i j : Nat, 0<i ∧ 0<j ∧ count F j * (x*x*count F (n+1)) + count F i = count F j := by
  have dp : 0<d := Nat.lt_trans (Nat.succ_pos _) lim
  have bd := Nat.mul_pos pos dp
  have sq : a*a ≤ b*b := Nat.le_trans (Nat.mul_le_mul_right a le) (Nat.mul_le_mul_left b le)
  have u : d ≤ d*d := by
    have l := Nat.mul_le_mul_left d (show 1 ≤ d from dp)
    rw [Nat.mul_one] at l
    exact l
  have bound : a*a*(n+1) < (b*d)*(b*d) := by
    have lt := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le lim u) (Nat.mul_pos pos pos)
    have goal := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (n+1) sq) lt
    rw [← Rational.N.mul_assoc (b*b) d d, Rational.N.mul_right_comm b b d,
      Rational.N.mul_assoc (b*d) b d] at goal
    exact goal
  refine ⟨_,_,Rational.N.sub_pos_of_lt bound,Nat.mul_pos bd bd,?_⟩
  have a' : count F ((b*d)*(b*d)) * (x*x*count F (n+1)) = count F (a*a*(n+1)) := by
    rw [count_mul F (b*d),count_mul F (a*a),count_mul F a,← h]
    fring
  rw [a',← count_add,Rational.N.add_sub_of_le (Nat.le_of_lt bound)]

theorem sample_speed (fix : ∀ x : F, x†=x) (pick : Nat → Nat → Nat) (cap : ∀ n a, pick n a ≤ 3)
    (n r s : Nat) (nr : n ≤ r) (ns : n ≤ s) : ∃ i j : Nat, 0<i ∧ 0<j ∧
    count F j * ((sample F pick r + -sample F pick s)*(sample F pick r + -sample F pick s)*count F (n+1)) +
      count F i = count F j := by
  obtain ⟨a,b,p,le,g⟩ := interval_distance (nested fix pick cap nr) (nested fix pick cap ns)
  have diff (x y : F) :
      count F (b*den n)*(x + -y) = count F b * (offset pick n x + -offset pick n y) := by
    unfold offset
    rw [count_mul]
    fring
  rcases g with h|h
  · exact speed_arithmetic (den_big n) p le ((diff _ _).trans h)
  rw [show (sample F pick r + -sample F pick s)*(sample F pick r + -sample F pick s) =
      (sample F pick s + -sample F pick r)*(sample F pick s + -sample F pick r) by fring]
  exact speed_arithmetic (den_big n) p le ((diff _ _).trans h)


#print axioms sample_num
#print axioms nested
#print axioms sample_speed
end Concise.FieldModel.Mesh
