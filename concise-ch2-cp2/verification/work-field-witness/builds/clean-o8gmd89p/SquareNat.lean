import RationalNat

/-!
Square roots of naturals and rational obstructions.

Starting at step 1, double the step until its square exceeds the input.
On return, compare the input with the square of each midpoint. The extra
natural argument bounds recursion only. No division is needed.
-/
set_option autoImplicit false

namespace Concise.FieldModel.Rational.Square

def Bracket (m s : Nat) := {k : Nat // k*k ≤ m ∧ m < (k+s)*(k+s)}

def bisect (m s : Nat) (h : Bracket m (s+s)) : Bracket m s :=
  let k := h.val
  if e : m < (k+s)*(k+s) then ⟨k, h.property.1, e⟩
  else ⟨k+s, Nat.le_of_not_lt e, by
    rw [Nat.add_assoc]
    exact h.property.2⟩

def search (m : Nat) : (fuel s : Nat) → 0 < s → m < s + fuel → Bracket m s
  | 0, s, hs, h =>
    ⟨0, Nat.zero_le _, by
      rw [Nat.zero_add]
      exact Nat.lt_of_lt_of_le h (Nat.le_mul_of_pos_right s hs)⟩
  | n+1, s, hs, h =>
    if e : m < s*s then ⟨0, Nat.zero_le _, by rw [Nat.zero_add]; exact e⟩
    else
      have bound : m < s+s+n := by
        apply Nat.lt_of_lt_of_le h
        rw [Nat.add_comm n 1, ← Nat.add_assoc]
        exact Nat.add_le_add_right (Nat.add_le_add_left hs s) n
      bisect m s (search m n (s+s) (Nat.add_pos_left hs s) bound)

def floorRoot (m : Nat) : Bracket m 1 :=
  search m m 1 (Nat.succ_pos 0) (by rw [Nat.add_comm]; exact Nat.lt_succ_self _)

#print axioms Bracket
#print axioms bisect
#print axioms search
#print axioms floorRoot

theorem square_product (a b : Nat) : a*b*(a*b) = a*a*(b*b) := by
  rw [N.mul_assoc, N.mul_left_comm b a b, N.mul_assoc]

theorem lt_of_square_lt {a b : Nat} (h : a*a < b*b) : a < b :=
  Nat.lt_of_not_ge (fun e => Nat.not_le_of_gt h (Nat.mul_le_mul e e))

/-- A cross product identity transfers the square equation to a new fraction. -/
theorem transfer {m a b c d : Nat} (hb : 0 < b)
    (eq : a*a = m*(b*b)) (cross : c*b = a*d) : c*c = m*(d*d) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hb hb)
  rw [← square_product, cross, square_product, eq, N.mul_right_comm]

/-- If a/b has square m, strictly between consecutive squares, replace it by
    (m*b - k*a)/(a - k*b). The replacement has a smaller positive denominator. -/
theorem descend {m k a b : Nat} (lo : k*k < m) (hi : m < (k+1)*(k+1))
    (hb : 0 < b) (eq : a*a = m*(b*b)) :
    ∃ c d : Nat, 0 < d ∧ d < b ∧ c*c = m*(d*d) := by
  have low : k*b < a := by
    apply lt_of_square_lt
    rw [square_product, eq]
    exact Nat.mul_lt_mul_of_pos_right lo (Nat.mul_pos hb hb)
  have high : a < k*b + b := by
    rw [← Nat.succ_mul]
    apply lt_of_square_lt
    rw [square_product, eq]
    exact Nat.mul_lt_mul_of_pos_right hi (Nat.mul_pos hb hb)
  let d := a - k*b
  have remEq : k*b + d = a := N.add_sub_of_le (Nat.le_of_lt low)
  have dlt : d < b := by
    apply Nat.lt_of_add_lt_add_left (n := k*b)
    rw [remEq]
    exact high
  have balance : (k*a)*b + a*d = (m*b)*b := by
    rw [N.mul_right_comm k, Nat.mul_comm (k*b), ← Nat.mul_add, remEq, eq, N.mul_assoc]
  have ka : k*a ≤ m*b := by
    apply Nat.le_of_mul_le_mul_right _ hb
    rw [← balance]
    exact Nat.le_add_right _ _
  refine ⟨m*b-k*a, d, N.sub_pos_of_lt low, dlt, transfer hb eq ?_⟩
  apply N.add_left_cancel (a := (k*a)*b)
  rw [← N.add_mul, N.add_sub_of_le ka, balance]

theorem irrational {m k : Nat} (lo : k*k < m) (hi : m < (k+1)*(k+1))
    {a b : Nat} (hb : 0 < b) (eq : a*a = m*(b*b)) : False := by
  suffices ∀ n a b : Nat, b ≤ n → 0 < b → a*a = m*(b*b) → False from
    this b a b (Nat.le_refl b) hb eq
  intro n
  induction n with
  | zero => exact fun _ _ le pos _ => Nat.not_le_of_gt pos le
  | succ n ih =>
    intro x y le pos square
    obtain ⟨c, d, hd, dy, newEq⟩ := descend lo hi pos square
    exact ih c d (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le dy le)) hd newEq

/-- Either give an integer square root or rule out *every* rational root. -/
def test (m : Nat) :
    {k : Nat // k*k = m} ⊕ PLift (∀ a b : Nat, 0 < b → a*a ≠ m*(b*b)) :=
  let k := floorRoot m
  if e : k.val*k.val = m then .inl ⟨k.val, e⟩
  else .inr ⟨fun _ _ => irrational (Nat.lt_of_le_of_ne k.property.1 e) k.property.2⟩

#print axioms square_product
#print axioms lt_of_square_lt
#print axioms transfer
#print axioms descend
#print axioms irrational
#print axioms test

end Concise.FieldModel.Rational.Square
