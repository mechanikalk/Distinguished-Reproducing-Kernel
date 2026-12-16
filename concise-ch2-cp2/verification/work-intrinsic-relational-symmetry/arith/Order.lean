namespace Concise.Front

theorem nonnegativeDistance {a b : Nat} (h : (Int.subNatNat a b).NonNeg) : b ≤ a := by
  unfold Int.subNatNat at h
  cases e : b-a with
  | zero => exact Nat.le_of_sub_eq_zero e
  | succ d => rw [e] at h; cases h

theorem bothPositive {a b : Nat} (h : Int.ofNat a < Int.ofNat b) : a < b :=
  nonnegativeDistance (a := b) (b := a+1) h

theorem bothNegative {a b : Nat} (h : Int.negSucc a < Int.negSucc b) : b < a := by
  cases a with
  | zero => change (Int.negSucc b).NonNeg at h; cases h
  | succ a => exact nonnegativeDistance (a:=a+1) (b:=b+1) h

theorem apart {a b : Nat} (h : Int.ofNat a < Int.negSucc b) : False := by
  change (Int.negSucc (b+a+1)).NonNeg at h
  cases h

theorem intAsym (x y : Int) (p : x < y) (q : y < x) : False := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact Nat.not_lt_of_ge (Nat.le_of_lt (bothPositive p)) (bothPositive q)
    | negSucc _ => exact apart p
  | negSucc a =>
    cases y with
    | ofNat _ => exact apart q
    | negSucc b => exact Nat.not_lt_of_ge (Nat.le_of_lt (bothNegative p)) (bothNegative q)

theorem positiveTest (a : Nat) :
    decide (0 < Int.ofNat a.succ) = true := by
  apply decide_eq_true
  change (Int.subNatNat a.succ 1).NonNeg
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ,Nat.zero_sub]
  exact Int.NonNeg.mk _

theorem negTest (a : Nat) : decide (Int.negSucc a < 0) = true := by
  cases a <;> rfl

theorem noPositive (a : Nat) : decide (0 < Int.negSucc a) = false := by rfl

theorem noNegative (a : Nat) : decide (Int.ofNat a < 0) = false := by rfl

theorem nonPos (a : Nat) : decide (Int.negSucc a ≤ 0) = true := by rfl

theorem nonNeg (a : Nat) : decide (0 ≤ Int.ofNat a) = true := by rfl

theorem asym (a b : Rat) (h : a.blt b = true) (k : b.blt a = true) : False := by
  unfold Rat.blt at h k
  have bottom (s t : Int) (x : decide (s<t) = true) (y : decide (t<s) = true) := intAsym s t (of_decide_eq_true x) (of_decide_eq_true y)
  cases p : a.num <;> cases q : b.num <;> rw [p,q] at h k
  · rename_i m n
    cases m <;> cases n
    · contradiction
    · rw [positiveTest] at k; contradiction
    · rw [positiveTest] at h; contradiction
    · rw [positiveTest,positiveTest] at h k
      exact bottom _ _ h k
  · rename_i m n
    cases m with
    | zero => contradiction
    | succ m => rw [positiveTest] at h; contradiction
  · rename_i m n
    cases n with
    | zero => contradiction
    | succ n => rw [positiveTest] at k; contradiction
  · rename_i m n
    rw [negTest] at h k
    exact bottom _ _ h k

theorem total : oldType% Rat.le_total := by
  intro a b
  change b.blt a = false ∨ a.blt b = false
  cases h : b.blt a with
  | false => exact .inl rfl
  | true =>
    cases k : a.blt b with
    | false => exact .inr rfl
    | true => exact False.elim (asym _ _ h k)

theorem reflexive : oldType% Rat.le_refl := fun {_} => Or.elim total id id

theorem strictOrder : oldType% Rat.lt_iff_le_not_ge := by
  intro a b
  change a.blt b = true ↔ b.blt a = false ∧ ¬ a.blt b = false
  constructor
  · intro h
    constructor
    · cases q : b.blt a with
      | false => rfl
      | true => exact False.elim (asym a b h q)
    · rw [h]; exact fun e => Bool.noConfusion e
  · intro p
    cases e : a.blt b with
    | true => rfl
    | false => exact False.elim (p.2 e)

end Concise.Front
