namespace Concise.Front

theorem natMulAssoc : oldType% Nat.mul_assoc := assoc
theorem natRightDist : oldType% Nat.right_distrib := plusTimes
theorem natCancellation : oldType% Nat.instAddCancelCommMonoid._proof_1 := ⟨fun _ _ _ => cancel⟩
theorem natOneLeft : oldType% Nat.instNonAssocSemiring._proof_1 := Nat.one_mul
theorem natOneRight : oldType% Nat.instNonAssocSemiring._proof_2 := Nat.mul_one
theorem natCastZero : oldType% Nat.instNonAssocSemiring._proof_3 := rfl
theorem natCastSucc : oldType% Nat.instNonAssocSemiring._proof_4 := fun _ => rfl
theorem natSemiAssoc : oldType% Nat.instNonUnitalSemiring._proof_1 := assoc
theorem natPowZero : oldType% Nat.instSemiring._proof_1 := fun _ => rfl
theorem natPowSucc : oldType% Nat.instSemiring._proof_2 := fun _ _ => rfl

theorem belowQuot {n k d : Nat} (h : n < d*k) (p : 0<d) : n/d < k := by
  apply Nat.lt_of_not_ge
  intro t
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left d t) (tight n d p).1) h

theorem stepGuess {n g : Nat} (h : n < g) : (g+n/g)/2 < g := by
  have p := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  have t := belowQuot (k:=1) (d:=g) (by rw [Nat.mul_one]; exact h) p
  have e := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t)
  apply belowQuot _ (Nat.succ_pos _)
  rw [e,Nat.add_zero,Nat.mul_comm,Nat.mul_succ,Nat.mul_one]
  exact Nat.lt_add_of_pos_right p

abbrev rootStep (n g : Nat) (h : ∀ y : Nat, y < g → Nat) : Nat :=
  let b := (g + n/g)/2
  if l : b < g then h b l else g

def approx (n f g : Nat) (h : g < f) :=
  WellFounded.Nat.fix.go (motive := fun _ => Nat) (fun x : Nat => x) (rootStep n) f g h

theorem belowRadicand (n f g : Nat) (h : g < f) : approx n f g h ≤ n := by
  induction f generalizing g with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    change (if p : (g+n/g)/2 < g then
        approx n f ((g+n/g)/2) (Nat.lt_of_lt_of_le p (Nat.le_of_lt_succ h)) else g) ≤ n
    by_cases p : (g+n/g)/2 < g
    · rw [dif_pos p]
      exact ih _ _
    rw [dif_neg p]
    exact Nat.le_of_not_gt (fun q => p (stepGuess q))

theorem rootBound (n : Nat) : n.sqrt ≤ n := by
  delta Nat.sqrt
  by_cases h : n ≤ 1
  · rw [if_pos h]
  rw [if_neg h]
  delta Nat.sqrt.iter WellFounded.Nat.fix
  exact belowRadicand _ _ _ _

theorem firstPieces (n : Nat) : (Nat.unpair n).1 ≤ n ∧ (Nat.unpair n).2 ≤ n := by
  delta Nat.unpair
  by_cases t : n - n.sqrt*n.sqrt < n.sqrt
  · rw [if_pos t]
    exact ⟨Nat.sub_le _ _,rootBound _⟩
  rw [if_neg t]
  exact ⟨rootBound _,Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)⟩

theorem fstLess {n m : Nat} (h : m < n) : (Nat.unpair m).1 < n :=
  Nat.lt_of_le_of_lt (firstPieces m).1 h

theorem sndLess {n m : Nat} (h : m < n) : (Nat.unpair m).2 < n :=
  Nat.lt_of_le_of_lt (firstPieces m).2 h

theorem dropTag {n d t : Nat} (h : n % d = t+1) (p : 1<d) : n/d < n := by
  have pos : 0 < n := by
    cases n with
    | zero =>
      have e := ConstructiveRoundtrip.division_decomposition 0 d (Nat.lt_trans (Nat.succ_pos _) p)
      rw [h] at e
      exact False.elim (Nat.succ_ne_zero _ e)
    | succ n => exact Nat.succ_pos _
  apply belowQuot _ (Nat.lt_trans (Nat.succ_pos _) p)
  have t : 2*n ≤ d*n := by rw [Nat.mul_comm 2, Nat.mul_comm d]; exact Nat.mul_le_mul_left n p
  change 2*n ≤ d*n at t
  rw [Nat.mul_comm 2,Nat.mul_succ,Nat.mul_one] at t
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) t

theorem priorLess {n : Nat} (p : ¬n=0) : n-1 < n := by
  cases n
  · exact False.elim (p rfl)
  exact Nat.lt_succ_self _

end Concise.Front
