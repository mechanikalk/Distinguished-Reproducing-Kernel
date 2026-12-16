namespace Concise.Front

universe u_1

theorem multiplicativeInverse : oldType% DivisionMonoid.toDivInvOneMonoid._proof_1 := by
  intro A a
  exact DivisionMonoid.inv_eq_of_mul 1 1 (one_mul _)

theorem risePower {A : Type u_1} [Monoid A] (a : A) (n : Nat) : a ^ (n+1) = a * a ^ n := by
  induction n with
  | zero => rw [pow_succ,pow_zero,one_mul,mul_one]
  | succ n h => rw [pow_succ a (n+1),h,mul_assoc,← pow_succ,h]

theorem cancelPowers {A : Type u_1} [Monoid A] {a b : A} (h : a*b=1)
    (n : Nat) : a^n * b^n = 1 := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul]
  | succ n ih => rw [pow_succ,risePower b,mul_assoc,← mul_assoc a b,h,one_mul,ih]

theorem unitsRight : oldType% Units.instMonoid._proof_1 := by
  intro A m n a
  exact cancelPowers a.val_inv n
theorem unitsLeft : oldType% Units.instMonoid._proof_2 := by
  intro A m n a
  exact cancelPowers a.inv_val n

theorem iterateInner {A : Type u_1} (f : A → A) (n : Nat) (x : A) :
    f^[n] (f x) = f (f^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n h => exact h (f x)

theorem iterateBack {A : Type u_1} {f g : A → A} (h : Function.LeftInverse g f)
    (n : Nat) : Function.LeftInverse g^[n] f^[n] := by
  intro x
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    exact (iterateInner g n (f^[n] (f x))).trans ((congrArg g (ih (f x))).trans (h x))

theorem permLeft : oldType% Equiv.Perm.instPowNat._proof_1 := by
  intro A f n
  exact iterateBack f.left_inv n
theorem permRight : oldType% Equiv.Perm.instPowNat._proof_2 := by
  intro A f n
  exact iterateBack f.right_inv n

theorem castNonnegative : oldType% Nat.cast_nonneg' := by
  intro A m o l z n
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n h =>
    rw [Nat.cast_succ]
    apply le_trans h
    exact (add_zero _).symm.le.trans (add_le_add_right zero_le_one _)

theorem scalarNonnegative : oldType% Nonneg.nsmul._proof_1 := by
  intro A m o l n x
  induction n with
  | zero => rw [zero_smul]
  | succ n h =>
    rw [succ_nsmul]
    apply le_trans h
    exact (add_zero _).symm.le.trans (add_le_add_right x.property _)

end Concise.Front
