namespace Concise.Front

theorem intDifference {x y a : Int} (h : y+ -x = a) : y = x+a := by
  rw [← h,intSwapSum x,combine,intSwapSum (-x),oppose,Int.add_zero]

theorem leWitness {x y : Int} : x ≤ y ↔ ∃ n : Nat, y = x+↑n := by
  constructor
  · intro h
    change (y+ -x).NonNeg at h
    cases e : y+ -x with
    | ofNat n => exact ⟨n,intDifference e⟩
    | negSucc n => rw [e] at h; cases h
  · rintro ⟨n,rfl⟩
    change (x+↑n+ -x).NonNeg
    rw [intSwapSum x,combine,oppose,Int.add_zero]
    exact Int.NonNeg.mk n

theorem ltWitness {x y : Int} : x < y ↔ ∃ n : Nat, 0<n ∧ y=x+↑n := by
  change x+1 ≤ y ↔ _
  apply Iff.trans leWitness
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨1+n,Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _),combine _ _ _⟩
  · rintro ⟨n,p,rfl⟩
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl _ p)
    | succ n =>
      refine ⟨n,?_⟩
      rw [combine,Nat.add_comm n 1]
      rfl

theorem intChain {x y z : Int} (h : x ≤ y) (k : y ≤ z) : x ≤ z := by
  obtain ⟨n,rfl⟩ := leWitness.mp h
  obtain ⟨m,rfl⟩ := leWitness.mp k
  exact leWitness.mpr ⟨n+m,combine _ _ _⟩

theorem strictChain {x y z : Int} (h : x < y) (k : y ≤ z) : x < z := intChain h k

theorem opposing {x y : Int} (h : x ≤ y) (k : y < x) : False := by
  obtain ⟨n,rfl⟩ := leWitness.mp h
  obtain ⟨m,p,e⟩ := ltWitness.mp k
  have z : Int.ofNat (n+m) = Int.ofNat 0 := by
    apply unshift (z:=x)
    rw [intSwapSum _ x]
    change x+((↑(n+m)):Int)=0+x
    rw [shiftZero]
    exact (combine _ _ _).symm.trans e.symm
  exact Nat.not_lt_of_ge (Nat.le_of_eq (Nat.eq_zero_of_add_eq_zero_left (Int.ofNat.inj z))) p

theorem intWeak {x y : Int} (h : x < y) : x ≤ y := by
  obtain ⟨n,p,t⟩ := ltWitness.mp h
  exact leWitness.mpr ⟨n,t⟩

theorem intUnique {x y : Int} (h : x ≤ y) (k : y ≤ x) : x=y := by
  obtain ⟨n,t⟩ := leWitness.mp h
  cases n with
  | zero => exact ((t.trans (Int.add_zero _))).symm
  | succ n => exact False.elim (opposing k (ltWitness.mpr ⟨_,Nat.succ_pos n,t⟩))

theorem intComplement {x y : Int} : ¬ y < x ↔ x ≤ y := by
  constructor
  · intro h
    cases e : y+ -x with
    | ofNat n => exact leWitness.mpr ⟨n,intDifference e⟩
    | negSucc n =>
      apply False.elim; apply h; apply ltWitness.mpr
      refine ⟨n+1,Nat.succ_pos _,?_⟩
      rw [intDifference e,combine]
      change x=x+(-(↑(n+1):Int)+↑(n+1))
      rw [intSwapSum (-_),oppose,Int.add_zero]
  · exact opposing

theorem strictByWeak {x y : Int} : x < y ↔ x ≤ y ∧ ¬y ≤ x := by
  constructor
  · intro h; exact ⟨intWeak h, fun k => opposing k h⟩
  · intro h
    by_cases p : x < y
    · exact p
    · exact False.elim (h.2 (intComplement.mp p))

theorem weighted {x y : Int} {k : Nat} (p : 0 < k) : x*↑k ≤ y*↑k ↔ x ≤ y := by
  constructor
  · intro h; apply intComplement.mp; intro e
    obtain ⟨d,m,rfl⟩ := ltWitness.mp e
    exact opposing h (ltWitness.mpr ⟨d*k,Nat.mul_pos m p,distR _ _ _⟩)
  · intro h
    obtain ⟨d,rfl⟩ := leWitness.mp h
    exact leWitness.mpr ⟨d*k,distR _ _ _⟩

theorem strictWeighted {x y : Int} {k : Nat} (p : 0 < k) : x*↑k < y*↑k ↔ x<y := by
  exact strictByWeak.trans ((and_congr (weighted p) (not_congr (weighted p))).trans strictByWeak.symm)

theorem negativeScale {x : Int} {d : Nat} (p : 0<d) (h : x < 0) : x*↑d < 0 := by
  have k := (strictWeighted p).mpr h
  rw [zeroProduct] at k; exact k

theorem positiveScale {x : Int} {d : Nat} (p : 0<d) : 0 < x*↑d ↔ 0 < x := by
  have k := strictWeighted (x:=0) (y:=x) p
  rw [zeroProduct] at k; exact k

theorem bothDecided {p q : Prop} [Decidable p] [Decidable q]
    (h : (decide p && decide q)=true) : p ∧ q := by
  cases f : decide p with
  | false => rw [f] at h; contradiction
  | true => rw [f] at h; exact ⟨of_decide_eq_true f,of_decide_eq_true h⟩

theorem lessCross (x y : Rat) :
    x.blt y = true ↔ x.num * ↑y.den < y.num * ↑x.den := by
  unfold Rat.blt
  split
  · next a =>
      have b := bothDecided a
      have c := (weighted x.den_pos).mpr b.2
      rw [zeroProduct] at c
      exact ⟨fun _ => strictChain (negativeScale y.den_pos b.1) c,fun _ => rfl⟩
  split
  · next a =>
      rw [a,zeroProduct]
      exact (Iff.intro of_decide_eq_true decide_eq_true).trans (positiveScale x.den_pos).symm
  split
  · next a =>
      have b := bothDecided a
      have c := (weighted x.den_pos).mpr b.2
      rw [zeroProduct] at c
      exact ⟨fun t => Bool.noConfusion t, fun h =>
        False.elim (intAsym _ _ ((positiveScale y.den_pos).mpr b.1) (strictChain h c))⟩
  · exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem leCross (x y : Rat) :
    x ≤ y ↔ x.num * ↑y.den ≤ y.num * ↑x.den := by
  change y.blt x = false ↔ _
  refine Iff.trans ?_ ((not_congr (lessCross y x)).trans intComplement)
  cases y.blt x
  · exact ⟨fun _ e => Bool.noConfusion e,fun _ => rfl⟩
  · exact ⟨fun h => Bool.noConfusion h,fun h => False.elim (h rfl)⟩

theorem antisymm : oldType% Rat.le_antisymm := by
  intro x y h k
  exact equivalentFractions (intUnique ((leCross _ _).mp h) ((leCross _ _).mp k))

theorem transitive : oldType% Rat.le_trans := by
  intro x y z h k
  have a := (weighted z.den_pos).mpr ((leCross _ _).mp h)
  have b := (weighted x.den_pos).mpr ((leCross _ _).mp k)
  rw [permute x.num,permute y.num] at a
  rw [permute z.num] at b
  exact (leCross _ _).mpr ((weighted y.den_pos).mp (intChain a b))

end Concise.Front
