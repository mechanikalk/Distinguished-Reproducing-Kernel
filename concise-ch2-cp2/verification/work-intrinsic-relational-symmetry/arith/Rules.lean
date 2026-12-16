namespace Concise.Front
attribute [local instance 2000] instPowNat instNatPowNat
open ConstructiveRoundtrip (division_decomposition)

theorem sameDen (x y : Rat) : Shows y (y.num * ↑x.den) (x.den*y.den) :=
  Nat.mul_comm y.den x.den ▸ scale (base y) x.den

theorem plusAssoc : oldType% Rat.add_assoc := by
  intro a b c
  have x := scale (scale (base a) b.den) c.den
  have y := scale (sameDen a b) c.den
  have z := scale (base c) (a.den*b.den)
  rw [Nat.mul_comm c.den] at z
  apply unique (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos) (showSum (showSum x y) z)
  rw [combine]
  exact showSum x (showSum y z)

theorem timesAssoc : oldType% Rat.mul_assoc := by
  intro a b c
  apply unique (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos)
    (showProduct (productBase a b) (base c))
  rw [intAssoc,assoc]
  exact showProduct (base a) (productBase b c)

theorem distributive : oldType% Rat.add_mul := by
  intro a b c
  have x := scale (base a) b.den
  have y := sameDen a b
  apply unique (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos)
    (showProduct (showSum x y) (base c))
  rw [distR]
  exact showSum (showProduct x (base c)) (showProduct y (base c))

theorem distributeLeft : oldType% Rat.mul_add := by
  intro a b c
  rw [commute,distributive,commute b,commute c]

theorem negCancel : oldType% Rat.neg_add_cancel := by
  intro a
  apply unique a.den_pos (showSum (showNegative (base a)) (base a))
  rw [intSwapSum,oppose]
  exact showZero _

theorem negProduct (a b : Rat) : -a*b = -(a*b) := by
  apply unique (Nat.mul_pos a.den_pos b.den_pos) (showProduct (showNegative (base a)) (base b))
  rw [negProd]
  exact showNegative (productBase a b)

theorem inverse : oldType% Rat.mul_inv_cancel := by
  intro a p
  have u := productBase a a⁻¹
  apply unique (Nat.mul_pos a.den_pos (a⁻¹).den_pos) u
  have t : a.num*(a⁻¹).num=↑(a.den*(a⁻¹).den) := by
    change a.num*(Rat.inv a).num=↑(a.den*(Rat.inv a).den)
    delta Rat.inv
    cases a using Rat.casesOn with
    | mk' z d pn rd =>
     cases z with
     | ofNat n =>
       cases n with
       | zero =>
         apply False.elim; apply p
         apply unique (Nat.pos_of_ne_zero pn) (base _)
         exact showZero _
       | succ n =>
         dsimp only
         rw [dif_neg (show ¬Int.ofNat n.succ < 0 from fun h => Nat.not_lt_zero _ (bothPositive h)),
             dif_pos (show Int.ofNat n.succ > 0 from of_decide_eq_true (positiveTest n))]
         exact exchange (Int.ofNat n.succ) (↑d:Int)
     | negSucc n =>
       dsimp only
       rw [dif_pos (of_decide_eq_true (negTest n))]
       change -(↑n.succ:Int)*(-↑d)=↑d*(↑n.succ:Int)
       rw [negProd,timesNeg,Int.neg_neg,exchange]
  rw [t]; exact showOne _

theorem remainderSpec {n q r : Nat} (p : n=2*q+r) (h : r<2) : n%2=r := by
  have u := tight n 2 (by exact Nat.succ_pos 1)
  have e : n/2=q := by
    have b : n<2*(q+1) := by rw [p,Nat.mul_succ]; exact Nat.add_lt_add_left h _
    have a : 2*q ≤ n := p.symm ▸ Nat.le_add_right _ _
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      exact fun k => Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left 2 k) u.1) b
    · apply Nat.le_of_not_gt
      exact fun k => Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left 2 k) a) u.2
  have k := division_decomposition n 2 (Nat.succ_pos 1)
  rw [e] at k
  exact cancel (k.trans p)

theorem parity (n : Nat) : (n%2=0 ∧ (n+1)%2=1) ∨ (n%2=1 ∧ (n+1)%2=0) := by
  have h := Nat.mod_lt n (Nat.succ_pos 1)
  have e := division_decomposition n 2 (Nat.succ_pos 1)
  cases k : n%2 with
  | zero =>
    rw [k] at e
    exact Or.inl ⟨rfl, remainderSpec (q:=n/2) (congrArg Nat.succ e.symm) (Nat.succ_lt_succ (Nat.succ_pos _))⟩
  | succ r =>
    rw [k] at h e
    cases r with
    | zero =>
      apply Or.inr; constructor
      · rfl
      · exact remainderSpec (q:=n/2+1) (congrArg Nat.succ e.symm) (Nat.succ_pos _)
    | succ r => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))

theorem intPow : oldType% Int.pow_succ := by
  intro x n
  cases x with
  | ofNat m => rfl
  | negSucc m =>
    change (if (n+1)%2=0 then (↑((m+1)^(n+1)):Int) else -↑((m+1)^(n+1))) =
      (if n%2=0 then (↑((m+1)^n):Int) else -↑((m+1)^n)) * (-(↑(m+1):Int))
    cases parity n with
    | inl h =>
      rw [if_pos h.1,if_neg (fun f => successor 0 (h.2.symm.trans f)),timesNeg]
      rfl
    | inr h =>
      rw [if_pos h.2,if_neg (fun f => successor 0 (h.1.symm.trans f)),negProd,timesNeg,Int.neg_neg]
      rfl

theorem power : oldType% Rat.pow_succ := by
  intro a n
  have k : (a^n).num.natAbs.Coprime a.den := by
    change (a.num^n).natAbs.Coprime a.den
    rw [intAbsPow]
    exact copFlip (copPowR (copFlip a.reduced) n)
  obtain ⟨s,t⟩ := noReduction (a^n) a k (copPowR a.reduced n)
  exact sameRat ((intPow a.num n).trans s.symm) t.symm

end Concise.Front
