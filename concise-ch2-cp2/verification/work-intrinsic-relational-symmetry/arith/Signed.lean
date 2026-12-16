namespace Concise.Front

def up : Int → Int
  | .ofNat n => .ofNat (n+1)
  | .negSucc 0 => .ofNat 0
  | .negSucc (n+1) => .negSucc n

def down : Int → Int
  | .ofNat 0 => .negSucc 0
  | .ofNat (n+1) => .ofNat n
  | .negSucc n => .negSucc (n+1)

theorem upDown (x : Int) : up (down x) = x := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem downUp (x : Int) : down (up x) = x := by
  cases x with
  | ofNat n => rfl
  | negSucc n => cases n <;> rfl

theorem diffZero (m : Nat) : Int.subNatNat m 0 = .ofNat m := by
  unfold Int.subNatNat
  rw [Nat.zero_sub]; rfl

theorem diffStep (m n : Nat) : Int.subNatNat (m+1) (n+1) = Int.subNatNat m n := by
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ,Nat.succ_sub_succ]

theorem upDiff (m n : Nat) : Int.subNatNat (m+1) n = up (Int.subNatNat m n) := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => rw [diffStep]; cases n <;> rfl
  | succ m ih =>
    cases n with
    | zero => rw [diffZero,diffZero]; rfl
    | succ n => rw [diffStep,diffStep]; exact ih n

theorem downDiff (m n : Nat) : Int.subNatNat m (n+1) = down (Int.subNatNat m n) := by
  have h := upDiff m (n+1)
  rw [diffStep] at h
  exact (downUp _).symm.trans (congrArg down h.symm)

theorem addUp (x y : Int) : x + up y = up (x+y) := by
  cases y with
  | ofNat n =>
    cases x with
    | ofNat m => rfl
    | negSucc m => exact upDiff n (m+1)
  | negSucc n =>
    cases n with
    | zero =>
      cases x with
      | ofNat m => exact (diffZero m).symm.trans ((diffStep m 0).symm.trans (upDiff _ _))
      | negSucc m => rfl
    | succ n =>
      cases x with
      | negSucc m => rfl
      | ofNat m => exact (diffStep m (n+1)).symm.trans (upDiff _ _)

theorem addDown (x y : Int) : x + down y = down (x+y) := by
  have h := addUp x (down y)
  rw [upDown] at h
  exact (downUp _).symm.trans (congrArg down h.symm)

theorem walk (P : Int → Prop) (z : P 0) (f : ∀ i, P i → P (up i)) (b : ∀ i, P i → P (down i)) :
    ∀ i, P i := by
  intro i
  cases i with
  | ofNat n =>
    induction n with
    | zero => exact z
    | succ n ih => exact f (Int.ofNat n) ih
  | negSucc n =>
    induction n with
    | zero => exact b 0 z
    | succ n ih => exact b (Int.negSucc n) ih

theorem combine : oldType% Int.add_assoc := by
  intro a b
  apply walk
  · rw [Int.add_zero,Int.add_zero]
  · intro i h; rw [addUp,addUp,addUp,h]
  · intro i h; rw [addDown,addDown,addDown,h]

theorem shiftZero (x : Int) : 0+x=x := (intSwapSum _ _).trans (Int.add_zero _)

theorem oppose (x : Int) : x + -x = 0 := by
  have z (n : Nat) : Int.subNatNat n n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (diffStep n n).trans ih
  cases x with
  | ofNat n => cases n with
    | zero => rfl
    | succ n => exact z (n+1)
  | negSucc n => exact z (n+1)

theorem unshift {x y z : Int} (h : x+z = y+z) : x=y := by
  have e := congrArg (fun a => a + -z) h
  change (x+z)+ -z = (y+z)+ -z at e
  rw [combine,combine,oppose,Int.add_zero,Int.add_zero] at e
  exact e

theorem negUniq {x y : Int} (h : x+y=0) : x = -y :=
  unshift (h.trans ((intSwapSum _ _).trans (oppose y)).symm)

theorem swapFour (a b c d : Int) : a+b+(c+d)=a+c+(b+d) := by
  rw [combine,combine,← combine b,intSwapSum b c,combine c]

theorem negPlus (x y : Int) : -(x+y) = -x + -y :=
  (negUniq (by rw [intSwapSum,swapFour,oppose,oppose,Int.add_zero])).symm

theorem negProd (x y : Int) : -x*y = -(x*y) := by
  cases y with
  | ofNat n => exact negTimesNat _ _
  | negSucc n =>
    have f (t : Int) : t*Int.negSucc n = -(t*(↑(n+1):Int)) := by
      cases t with
      | ofNat m => rfl
      | negSucc m =>
        change Int.ofNat ((m+1)*(n+1)) = -Int.negOfNat ((m+1)*(n+1))
        cases (m+1)*(n+1) <;> rfl
    rw [f,f,negTimesNat]

theorem timesNeg (x y : Int) : x*(-y) = -(x*y) := by
  rw [exchange,negProd,exchange]

theorem absCast (n : Nat) : (↑n : Int).natAbs = n := rfl

theorem intAssoc : oldType% Int.mul_assoc := by
  have f (m n r : Nat) : (↑m : Int)*↑n*↑r = ↑m*(↑n*↑r) := congrArg Int.ofNat (assoc m n r)
  have g (x : Int) (n r : Nat) : x*↑n*↑r = x*(↑n*↑r) := by
    cases x with
    | ofNat m => exact f m n r
    | negSucc m =>
      change (-(↑(m+1):Int))*↑n*↑r = -(↑(m+1):Int)*(↑n*↑r)
      rw [negProd,negProd,negProd,f]
  have k (x y : Int) (r : Nat) : x*y*↑r = x*(y*↑r) := by
    cases y with
    | ofNat n => exact g x n r
    | negSucc m =>
      change x*(-(↑(m+1):Int))*↑r = x*(-(↑(m+1):Int)*↑r)
      rw [timesNeg,negProd,negProd,timesNeg,g]
  intro x y z
  cases z with
  | ofNat r => exact k x y r
  | negSucc m =>
    change x*y*(-(↑(m+1):Int)) = x*(y*(-(↑(m+1):Int)))
    rw [timesNeg,timesNeg,timesNeg,k]

theorem natNext (x : Int) (n : Nat) : x*(↑(n+1):Int) = x*↑n+x := by
  cases x with
  | ofNat m => rfl
  | negSucc m =>
    change (-(↑(m+1):Int))*↑(n+1) = (-(↑(m+1):Int))*↑n + -(↑(m+1):Int)
    rw [negProd,negProd,← negPlus]
    rfl

theorem timesUp (x y : Int) : x*up y=x*y+x := by
  cases y with
  | ofNat n => exact natNext _ _
  | negSucc m =>
    have e : up (Int.negSucc m) = -(↑m:Int) := by cases m <;> rfl
    rw [e,timesNeg]
    change _ = x*(-(↑(m+1):Int))+x
    rw [timesNeg,natNext,negPlus,combine,intSwapSum (-x),oppose,Int.add_zero]

theorem timesDown (x y : Int) : x*down y=x*y+ -x := by
  have e := timesUp x (down y)
  rw [upDown] at e
  rw [e,combine,oppose,Int.add_zero]

theorem intDist : oldType% Int.mul_add := by
  intro a b
  apply walk
  · rw [Int.add_zero,Int.mul_zero,Int.add_zero]
  · intro i h; rw [addUp,timesUp,timesUp,h,combine]
  · intro i h; rw [addDown,timesDown,timesDown,h,combine]

theorem distR : oldType% Int.add_mul := by
  intro x y z
  rw [exchange,intDist,exchange z,exchange z]

theorem fourMul (a b c d : Int) : a*b*(c*d) = a*c*(b*d) := by
  rw [intAssoc,intAssoc,← intAssoc b,exchange b c,intAssoc c]

theorem permute (a b c : Int) : a*b*c = a*c*b := by
  rw [intAssoc,exchange b,intAssoc]

theorem mulEqual {a b : Int} {k : Nat} (p : 0 < k) (h : a*↑k = b*↑k) : a = b := by
  have e : (a + -b)*↑k = 0 := by rw [distR,negProd,h,oppose]
  have z := congrArg Int.natAbs e
  rw [intAbsMul,absCast,Nat.mul_comm] at z
  have zz := Nat.le_of_mul_le_mul_left (b:=0) (Nat.le_of_eq z) p
  have m : a + -b = 0 := by
    cases t : a + -b with
    | ofNat i =>
      rw [t] at zz
      exact congrArg Int.ofNat (Nat.le_antisymm zz (Nat.zero_le _))
    | negSucc i =>
      rw [t] at zz
      exact False.elim (Nat.not_lt_of_ge zz (Nat.succ_pos _))
  exact (negUniq m).trans (Int.neg_neg _)

theorem rewriteAbs (m : Int) (d : Nat) (h : d ≠ 0) :
    (m / (m.natAbs.gcd d : Int)) * (m.natAbs.gcd d : Int) = m := by
  have u := (exactAbs m d h)
  have k := exactQuotient (gcdPos (a:=m.natAbs) h) (euclidDvd _ _).1
  have e : (m / (m.natAbs.gcd d:Int)).natAbs * m.natAbs.gcd d = m.natAbs := by
    rw [u,Nat.mul_comm,k]
  cases m with
  | ofNat n => exact congrArg Int.ofNat e
  | negSucc n =>
    generalize t : (Int.negSucc n).natAbs.gcd d = g at e ⊢
    have p : 0 < g := t ▸ gcdPos h
    cases g with
    | zero => exact False.elim (Nat.lt_irrefl 0 p)
    | succ g => exact congrArg Int.negOfNat e

end Concise.Front
