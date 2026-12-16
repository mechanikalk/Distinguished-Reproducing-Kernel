namespace Concise.Front

theorem exchange : oldType% Int.mul_comm := by
  intro a b
  cases a <;> cases b
  · exact congrArg Int.ofNat (Nat.mul_comm _ _)
  · exact congrArg Int.negOfNat (Nat.mul_comm _ _)
  · exact congrArg Int.negOfNat (Nat.mul_comm _ _)
  · exact congrArg Int.ofNat (Nat.mul_comm _ _)

theorem sameRat {a b : Rat} (h : a.num = b.num) (k : a.den = b.den) : a = b := by
  cases a using Rat.casesOn with
  | mk' x d p q =>
    cases b using Rat.casesOn with
    | mk' y e r s =>
      change x=y at h
      change d=e at k
      cases h
      cases k
      rfl

theorem numTimes (a b : Rat) :
    (a*b).num = a.num / (a.num.natAbs.gcd b.den : Int) *
      (b.num / (b.num.natAbs.gcd a.den : Int)) := by
  change (Rat.mul a b).num = _
  delta Rat.mul
  rfl

theorem denTimes (a b : Rat) :
    (a*b).den = a.den / b.num.natAbs.gcd a.den * (b.den / a.num.natAbs.gcd b.den) := by
  change (Rat.mul a b).den = _
  delta Rat.mul
  rfl

theorem commute : oldType% Rat.mul_comm := by
  intro a b
  apply sameRat
  · rw [numTimes,numTimes,exchange]
  · rw [denTimes,denTimes,Nat.mul_comm]

theorem noReduction (a b : Rat) (h : a.num.natAbs.Coprime b.den)
    (k : b.num.natAbs.Coprime a.den) :
    (a*b).num = a.num * b.num ∧ (a*b).den = a.den * b.den := by
  change a.num.natAbs.gcd b.den = 1 at h
  change b.num.natAbs.gcd a.den = 1 at k
  rw [numTimes,denTimes,h,k,divUnit,divUnit]
  change a.num / (1:Int) * (b.num / (1:Int)) = _ ∧ _
  rw [edivUnit,edivUnit]
  exact ⟨rfl,rfl⟩

theorem unitTimes : oldType% Rat.one_mul := by
  intro a
  have h := noReduction 1 a (copFlip (unitGcd _)) (unitGcd _)
  exact sameRat (h.1.trans (Int.one_mul _)) (h.2.trans (Nat.one_mul _))

theorem timesUnit : oldType% Rat.mul_one := fun a => (commute a 1).trans (unitTimes a)

theorem selfDiv {d : Nat} (p : 0 < d) : d/d = 1 := by
  have h := exactQuotient p (show d ∣ d from ⟨1,(Nat.mul_one d).symm⟩)
  have t : d*(d/d)=d*1 := h.trans (Nat.mul_one _).symm
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq t) p)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq t.symm) p)

theorem zeroProduct (x : Int) : (0:Int)*x=0 := by
  cases x with
  | ofNat a => exact congrArg Int.ofNat (Nat.zero_mul a)
  | negSucc a => exact congrArg Int.negOfNat (Nat.zero_mul (a+1))

theorem zeroTimes : oldType% Rat.zero_mul := by
  intro b
  apply sameRat
  · rw [numTimes]
    change (0:Int) / (Nat.gcd 0 b.den : Int) * (b.num / (b.num.natAbs.gcd 1 : Int)) = 0
    have z : (0:Nat)/b.den = 0 := Nat.le_antisymm
      (Nat.le_of_mul_le_mul_left (a:=0/b.den) (b:=0) (tight 0 b.den b.den_pos).1 b.den_pos) (Nat.zero_le _)
    have w : (0:Int) / (b.den:Int) = 0 := congrArg Int.ofNat z
    rw [zeroGcd,w]
    exact zeroProduct _
  · rw [denTimes]
    change (1:Nat) / b.num.natAbs.gcd 1 * (b.den / Nat.gcd 0 b.den) = 1
    rw [unitGcd,divUnit,zeroGcd,selfDiv b.den_pos]

theorem timesZero : oldType% Rat.mul_zero := fun a => (commute a 0).trans (zeroTimes a)

theorem intSwapSum : oldType% Int.add_comm := by
  intro a b
  cases a <;> cases b
  · exact congrArg Int.ofNat (Nat.add_comm _ _)
  · rfl
  · rfl
  · exact congrArg (fun x => Int.negSucc x.succ) (Nat.add_comm _ _)

theorem sumWhenReduced (a b : Rat) (p : a.den.gcd b.den = 1) :
    (a+b).num = a.num*(b.den:Int)+b.num*(a.den:Int) ∧ (a+b).den = a.den*b.den := by
  change (Rat.add a b).num = _ ∧ (Rat.add a b).den = _
  delta Rat.add
  dsimp only
  rw [dif_pos p]
  exact ⟨rfl,rfl⟩

theorem rightUnit (a : Int) : a*1 = a := (exchange a 1).trans (Int.one_mul a)

theorem plusZero : oldType% Rat.add_zero := by
  intro a
  have h := sumWhenReduced a 0 (unitGcd _)
  apply sameRat
  · exact h.1.trans (by change a.num * 1 + 0 * (a.den : Int) = _
                        rw [rightUnit,zeroProduct,Int.add_zero])
  · exact h.2.trans (Nat.mul_one _)

theorem zeroPlus : oldType% Rat.zero_add := by
  intro a
  have h := sumWhenReduced 0 a ((flipGcd _ _).trans (unitGcd _))
  apply sameRat
  · exact h.1.trans (by change 0 * (a.den:Int) + a.num * 1 = _
                        rw [intSwapSum,rightUnit,zeroProduct,Int.add_zero])
  · exact h.2.trans (Nat.one_mul _)

theorem normalizeSame {x y : Int} {a b g h : Nat} {m n p q r s t u}
    (e : x=y) (f : a=b) (z : g=h) :
    Rat.maybeNormalize x a g m n p q = Rat.maybeNormalize y b h r s t u := by
  cases e
  cases f
  cases z
  rfl

theorem addCommute : oldType% Rat.add_comm := by
  intro a b
  change Rat.add a b = Rat.add b a
  delta Rat.add
  dsimp only
  have flip := flipGcd b.den a.den
  by_cases p : a.den.gcd b.den = 1
  · rw [dif_pos p,dif_pos (flip.trans p)]
    exact sameRat (intSwapSum _ _) (Nat.mul_comm _ _)
  · rw [dif_neg p,dif_neg (show b.den.gcd a.den ≠ 1 from fun h => p (flip.symm.trans h))]
    apply normalizeSame
    · rw [flip,intSwapSum]
    · rw [flip]
      let g := a.den.gcd b.den
      have d := euclidDvd a.den b.den
      have pg : 0 < g := gcdPos b.den_nz
      have e : ∀ m n : Nat, g ∣ m → g ∣ n → m/g*n=n/g*m := by
        intro m n hm hn
        calc
          _ = m/g*(g*(n/g)) := by rw [exactQuotient pg hn]
          _ = n/g*m := by rw [← assoc,Nat.mul_comm _ g, exactQuotient pg hm,Nat.mul_comm]
      exact e a.den b.den d.1 d.2
    · rw [flip,intSwapSum]

theorem negTimesNat (x : Int) (n : Nat) : -x*(n:Int) = -(x*(n:Int)) := by
  cases x with
  | ofNat a =>
    cases a with
    | zero =>
      change (0:Int)*(n:Int) = -((0:Int)*(n:Int))
      rw [zeroProduct]
      rfl
    | succ a => rfl
  | negSucc a =>
    change Int.ofNat ((a+1)*n) = -Int.negOfNat ((a+1)*n)
    cases (a+1)*n <;> rfl

theorem subtract : oldType% Rat.sub_eq_add_neg := by
  intro a b
  change Rat.sub a b = Rat.add a (-b)
  delta Rat.sub Rat.add
  dsimp only
  by_cases p : a.den.gcd b.den = 1
  · rw [dif_pos p,dif_pos (show a.den.gcd (-b).den = 1 from p)]
    exact sameRat (congrArg (fun x => _ + x) (negTimesNat b.num a.den).symm) rfl
  · rw [dif_neg p,dif_neg (show a.den.gcd (-b).den ≠ 1 from p)]
    have e : a.num*(↑(b.den/(a.den.gcd b.den))) - b.num*(↑(a.den/(a.den.gcd b.den))) =
             a.num*(↑(b.den/(a.den.gcd b.den))) + -b.num*(↑(a.den/(a.den.gcd b.den))) := by
      rw [negTimesNat]
      rfl
    exact normalizeSame e rfl (congrArg (fun x : Int => x.natAbs.gcd _) e)

end Concise.Front
