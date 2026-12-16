namespace Concise.Front
attribute [local instance 2000] instPowNat instNatPowNat
open ConstructiveRoundtrip (division_decomposition)

theorem assoc (x y z : Nat) : x*y*z = x*(y*z) := by
  induction z with
  | zero => rfl
  | succ z h => rw [Nat.mul_succ,Nat.mul_succ y,Nat.mul_add,h]

theorem plusTimes (x y z : Nat) : (x+y)*z = x*z+y*z := by
  rw [Nat.mul_comm _ z,Nat.mul_add,Nat.mul_comm z x,Nat.mul_comm z y]

theorem chain {d x y : Nat} (a : d ∣ x) (b : x ∣ y) : d ∣ y := by
  obtain ⟨t,h⟩ := b
  rw [h]
  exact times a _

theorem removeLeft {d x y : Nat} (a : d ∣ x) (b : d ∣ x+y) : d ∣ y := by
  obtain ⟨r,e⟩ := a
  obtain ⟨s,w⟩ := b
  cases d with
  | zero =>
    rw [Nat.zero_mul] at e w
    rw [e,Nat.zero_add] at w
    exact ⟨0,w⟩
  | succ d =>
    have q : (d+1)*r ≤ (d+1)*s := by rw [← e,← w]; exact Nat.le_add_right _ _
    obtain ⟨z,hz⟩ := extend (Nat.le_of_mul_le_mul_left q (Nat.succ_pos _))
    refine ⟨z,cancel (a:=x) ?_⟩
    rw [w,hz,Nat.mul_add,← e]

theorem bezout (x y : Nat) :
    ∃ r s, x*r = x.gcd y + y*s ∨ y*s = x.gcd y + x*r := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    cases x with
    | zero =>
      refine ⟨0,1,.inr ?_⟩
      rw [zeroGcd,Nat.mul_one]; rfl
    | succ x =>
      let m := x+1
      have p : 0 < m := Nat.succ_pos x
      have e := division_decomposition y m p
      obtain ⟨r,s,h⟩ := ih _ (Nat.mod_lt y p) m
      rw [succGcd]
      refine ⟨s+(y/m)*r,r,?_⟩
      have yr : y*r = m*(y/m)*r + y%m*r := by
        rw [← plusTimes,e]
      rw [yr,assoc m,Nat.mul_add]
      cases h with
      | inl q =>
        right
        rw [q,Nat.add_left_comm,Nat.add_comm (m*(y/m*r))]
      | inr q =>
        left
        rw [q,Nat.add_assoc,Nat.add_comm (y%m*r)]

theorem dropCoprime {x y z d : Nat} (cop : Nat.Coprime x y)
    (a : d ∣ x*z) (b : d ∣ y) : d ∣ z := by
  obtain ⟨r,s,h⟩ := bezout x y
  have l : d ∣ x*r*z := by
    rw [assoc,Nat.mul_comm r,← assoc]
    exact times a _
  have k := times (times b s) z
  cases h with
  | inl e =>
    rw [e,plusTimes,cop,Nat.one_mul,Nat.add_comm] at l
    exact removeLeft k l
  | inr e =>
    rw [e,plusTimes,cop,Nat.one_mul,Nat.add_comm] at k
    exact removeLeft l k

theorem unitOfDvd {u : Nat} (h : u ∣ 1) : u = 1 := by
  have le := dvdBound (Nat.succ_pos _) h
  have p : u ≠ 0 := by
    intro e
    obtain ⟨k,hk⟩ := h
    rw [e,Nat.zero_mul] at hk
    exact successor _ hk
  exact Nat.le_antisymm le (Nat.pos_of_ne_zero p)

theorem copFlip {a b : Nat} (h : Nat.Coprime a b) : Nat.Coprime b a :=
  (flipGcd b a).trans h

theorem copTimes {x y z : Nat} (a : Nat.Coprime x z) (b : Nat.Coprime y z) :
    Nat.Coprime (x*y) z := by
  have e := euclidDvd (x*y) z
  have f := greatest (dropCoprime a e.1 e.2) e.2
  rw [b] at f
  exact unitOfDvd f

theorem copRight {x y z : Nat} (a : Nat.Coprime x y) (b : Nat.Coprime x z) :
    Nat.Coprime x (y*z) := copFlip (copTimes (copFlip a) (copFlip b))

theorem copParts {x y a b : Nat} (p : Nat.Coprime x y) (h : a ∣ x) (k : b ∣ y) :
    Nat.Coprime a b := by
  have e := euclidDvd a b
  have f := greatest (chain e.1 h) (chain e.2 k)
  rw [p] at f
  exact unitOfDvd f

theorem copPowR {a b : Nat} (p : Nat.Coprime a b) (n : Nat) : Nat.Coprime a (b^n) := by
  induction n with
  | zero => exact unitGcd a
  | succ n h => exact copRight h p

theorem powGcd : oldType% Nat.Coprime.pow :=
  fun m n h => copFlip (copPowR (copFlip (copPowR h n)) m)

theorem intAbsPow : oldType% Int.natAbs_pow := by
  intro a n
  cases a with
  | ofNat a => rfl
  | negSucc a =>
    change (if n%2 = 0 then Int.ofNat ((a+1)^n) else -Int.ofNat ((a+1)^n)).natAbs = (a+1)^n
    by_cases h : n%2 = 0
    · rw [if_pos h]; rfl
    · rw [if_neg h,Int.natAbs_neg]; rfl

theorem intAbsMul : oldType% Int.natAbs_mul := by
  intro a b
  cases a <;> cases b
  · rfl
  · exact Int.natAbs_negOfNat _
  · exact Int.natAbs_negOfNat _
  · rfl

theorem powZero : oldType% Rat.pow_zero := by
  intro a
  cases a using Rat.casesOn with
  | mk' n d h r =>
    cases n <;> rfl

theorem gcdPos {a d : Nat} (p : d ≠ 0) : 0 < a.gcd d := by
  obtain ⟨r,e⟩ := (euclidDvd a d).2
  cases h : a.gcd d with
  | zero => rw [h,Nat.zero_mul] at e; exact False.elim (p e)
  | succ _ => exact Nat.succ_pos _

theorem exactAbs (num : Int) (den : Nat) (dn : den ≠ 0) :
    (num / (num.natAbs.gcd den : Int)).natAbs = num.natAbs / num.natAbs.gcd den := by
  have q := euclidDvd num.natAbs den
  have p : 0 < num.natAbs.gcd den := gcdPos dn
  generalize num.natAbs.gcd den = g at q p ⊢
  have eq : (num / (g : Int)).natAbs = num.natAbs/g := by
    cases num with
    | ofNat n => rfl
    | negSucc n =>
      have t := tight n g p
      have w : g*((n+1)/g) = n+1 := exactQuotient p q.1
      have x : (n+1)/g ≤ n/g+1 := Nat.le_of_mul_le_mul_left
        (Nat.le_trans (Nat.le_of_eq w) t.2) p
      have y : n/g < (n+1)/g := by
        apply Nat.lt_of_not_ge
        intro k
        exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left g k) t.1)
          (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) w.symm)
      cases g with
      | zero => exact False.elim (Nat.lt_irrefl 0 p)
      | succ g => exact Nat.le_antisymm y x
  exact eq

theorem crossReduced (a b : Rat) :
    (a.num.natAbs / a.num.natAbs.gcd b.den).Coprime
      (a.den / b.num.natAbs.gcd a.den * (b.den / a.num.natAbs.gcd b.den)) := by
  apply copRight
  · apply copParts a.reduced
    · exact ⟨_, (exactQuotient (gcdPos b.den_nz) (euclidDvd _ _).1).symm.trans (Nat.mul_comm _ _)⟩
    · exact ⟨_, (exactQuotient (gcdPos a.den_nz) (euclidDvd _ _).2).symm.trans (Nat.mul_comm _ _)⟩
  · exact shrink (gcdPos b.den_nz) rfl

theorem productReduced : oldType% Rat.mul._proof_3 := by
  intro a b
  change (a.num / (a.num.natAbs.gcd b.den : Int) * (b.num / (b.num.natAbs.gcd a.den : Int))).natAbs.Coprime
    (a.den / b.num.natAbs.gcd a.den * (b.den / a.num.natAbs.gcd b.den))
  rw [intAbsMul,exactAbs _ _ b.den_nz,exactAbs _ _ a.den_nz]
  apply copTimes (crossReduced a b)
  rw [Nat.mul_comm]
  exact crossReduced b a

theorem nontrivial : oldType% Rat.commGroupWithZero._proof_6 :=
  ⟨0, 1, fun h => Nat.noConfusion (congrArg (fun a : Rat => a.num.natAbs) h)⟩

end Concise.Front
