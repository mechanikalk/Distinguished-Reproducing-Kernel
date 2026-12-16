namespace Concise.Front

theorem sumDvd {d x y : Nat} (h : d ∣ x) (k : d ∣ y) : d ∣ x+y := by
  obtain ⟨a,e⟩ := h
  obtain ⟨b,f⟩ := k
  exact ⟨a+b, by rw [e,f,Nat.mul_add]⟩

theorem distance (x y : Nat) :
    x = y + (Int.subNatNat x y).natAbs ∨ y = x + (Int.subNatNat x y).natAbs := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => exact .inl rfl
    | succ y => exact .inr (Nat.zero_add _).symm
  | succ x ih =>
    cases y with
    | zero =>
      left
      unfold Int.subNatNat
      rw [Nat.zero_sub,Nat.zero_add]
      rfl
    | succ y =>
      have e : Int.subNatNat (x+1) (y+1) = Int.subNatNat x y := by
        unfold Int.subNatNat
        rw [Nat.succ_sub_succ,Nat.succ_sub_succ]
      rw [e,Nat.succ_add,Nat.succ_add]
      cases ih y with
      | inl z => exact .inl (congrArg Nat.succ z)
      | inr z => exact .inr (congrArg Nat.succ z)

theorem sumAbs (x y : Int) :
    (x+y).natAbs = x.natAbs + y.natAbs ∨
    x.natAbs = y.natAbs + (x+y).natAbs ∨ y.natAbs = x.natAbs + (x+y).natAbs := by
  cases x with
  | ofNat x =>
    cases y with
    | ofNat y => exact .inl rfl
    | negSucc y => exact .inr (distance _ _)
  | negSucc x =>
    cases y with
    | ofNat y =>
      cases distance y (x+1) with
      | inl h => exact .inr (.inr h)
      | inr h => exact .inr (.inl h)
    | negSucc y =>
      left
      change (x+y).succ.succ = x.succ + y.succ
      rw [Nat.succ_add]; rfl

theorem stripSum {d : Nat} {x y : Int} (h : d ∣ (x+y).natAbs) :
    (d ∣ x.natAbs → d ∣ y.natAbs) ∧ (d ∣ y.natAbs → d ∣ x.natAbs) := by
  cases sumAbs x y with
  | inl e =>
    rw [e] at h
    exact ⟨fun k => removeLeft k h,fun k => removeLeft k (by rw [Nat.add_comm]; exact h)⟩
  | inr e =>
    cases e with
    | inl a =>
      constructor
      · intro k
        rw [a,Nat.add_comm] at k
        exact removeLeft h k
      · intro k
        exact Eq.mpr (congrArg (fun t => d ∣ t) a) (sumDvd k h)
    | inr a =>
      constructor
      · intro k
        exact Eq.mpr (congrArg (fun t => d ∣ t) a) (sumDvd k h)
      · intro k
        rw [a,Nat.add_comm] at k
        exact removeLeft h k

theorem gcdSame {x y z : Nat} (p : y ≠ 0) (q : z ≠ 0) (h : y ∣ z)
    (r : Nat.gcd x z ∣ y) : Nat.gcd x y = Nat.gcd x z := by
  have a := euclidDvd x y
  exact Nat.le_antisymm
    (dvdBound (gcdPos q) (greatest a.1 (chain a.2 h)))
    (dvdBound (gcdPos p) (greatest (euclidDvd x z).1 r))

theorem jointGcd (a b : Rat) (g ad bd : Nat) (hg : g = a.den.gcd b.den)
    (had : ad = a.den/g) (hbd : bd = b.den/g) (x y : Int)
    (hx : x.natAbs = a.num.natAbs*bd) (hy : y.natAbs = b.num.natAbs*ad) :
    (x+y).natAbs.gcd g = (x+y).natAbs.gcd (ad*b.den) := by
  have gp : 0 < g := hg.symm ▸ gcdPos b.den_nz
  have d := euclidDvd a.den b.den
  rw [← hg] at d
  have ea : ad*g = a.den := by rw [Nat.mul_comm,had,exactQuotient gp d.1]
  have eb : bd*g = b.den := by rw [Nat.mul_comm,hbd,exactQuotient gp d.2]
  have rel : ad.Coprime bd := by rw [had,hbd]; exact shrink gp hg
  let n := (x+y).natAbs
  have na : Nat.Coprime n ad := by
    have t := euclidDvd n ad
    have ky : n.gcd ad ∣ y.natAbs := by rw [hy,Nat.mul_comm]; exact times t.2 _
    have kx := (stripSum (x:=x) (y:=y) t.1).2 ky
    rw [hx,Nat.mul_comm] at kx
    have u := greatest (dropCoprime (copFlip rel) kx t.2) (times t.2 g)
    rw [ea,a.reduced] at u
    exact unitOfDvd u
  have nb : Nat.Coprime n bd := by
    have t := euclidDvd n bd
    have kx : n.gcd bd ∣ x.natAbs := by rw [hx,Nat.mul_comm]; exact times t.2 _
    have ky := (stripSum (x:=x) (y:=y) t.1).1 kx
    rw [hy,Nat.mul_comm] at ky
    have u := greatest (dropCoprime rel ky t.2) (times t.2 g)
    rw [eb,b.reduced] at u
    exact unitOfDvd u
  have adp : 0 < ad := by rw [had]; exact divDvd a.den_pos d.1
  apply gcdSame (Nat.ne_of_gt gp) (Nat.ne_of_gt (Nat.mul_pos adp b.den_pos))
  · rw [Nat.mul_comm]; exact times d.2 _
  · have z := euclidDvd n (ad*b.den)
    have w := z.2
    have e : ad*b.den = ad*bd*g := by rw [assoc,eb]
    have q : Nat.gcd n (ad*b.den) ∣ ad*bd*g := by
      rw [← e]; exact w
    exact dropCoprime (copFlip (copRight na nb)) q z.1

theorem addReduced : oldType% Rat.add.aux := by
  intro a b g ad bd hg ha hb
  exact jointGcd a b g ad bd hg ha hb _ _ (intAbsMul _ _) (intAbsMul _ _)

theorem subReduced : oldType% Rat.sub.aux := by
  intro a b g ad bd hg ha hb
  exact jointGcd a b g ad bd hg ha hb _ (-(b.num*(ad:Int))) (intAbsMul _ _)
    ((Int.natAbs_neg _).trans (intAbsMul _ _))

end Concise.Front
