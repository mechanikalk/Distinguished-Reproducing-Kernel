import NativeReplayPointGround

/-! Signed induction for the literal graphs. All comparison lemmas
below are proved from constructor equations, without using a chart. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SignedInduction

theorem walk (P : Int → Prop) (base : P 0)
    (step : ∀ a, P a ↔ P (nextLiteral a)) (a : Int) : P a := by
  cases a with
  | ofNat n =>
    induction n with
    | zero => exact base
    | succ n ih => exact (step (.ofNat n)).mp ih
  | negSucc n =>
    induction n with
    | zero => exact (step (.negSucc .zero)).mpr base
    | succ n ih => exact (step (.negSucc (.succ n))).mpr ih

private theorem next_inj {a b : Int} (e : nextLiteral a=nextLiteral b) : a=b := by
  have pred (x : Int) : -nextLiteral (-nextLiteral x)=x := by
    cases x with
    | ofNat n => cases n <;> rfl
    | negSucc n => cases n <;> rfl
  exact (pred a).symm.trans ((congrArg (fun x => -nextLiteral (-x)) e).trans (pred b))

private theorem both_succ (n m : Nat) :
    Int.subNatNat n.succ m.succ=Int.subNatNat n m := by
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]

private theorem zero_right (n : Nat) : Int.subNatNat n 0=Int.ofNat n :=
  Int.subNatNat_of_sub_eq_zero (Nat.zero_sub _)

private theorem down (n m : Nat) :
    nextLiteral (Int.subNatNat n m.succ)=Int.subNatNat n m := by
  induction n generalizing m with
  | zero => cases m <;> rfl
  | succ n ih =>
    cases m with
    | zero => rw [both_succ,zero_right,zero_right]; rfl
    | succ m => rw [both_succ,both_succ]; exact ih _

private theorem up (n m : Nat) :
    nextLiteral (Int.subNatNat n m)=Int.subNatNat n.succ m :=
  (congrArg nextLiteral (both_succ n m).symm).trans (down n.succ m)

theorem shift_add (a b : Int) : a+nextLiteral b=nextLiteral (a+b) := by
  cases a with
  | ofNat n =>
    cases b with
    | ofNat m => rfl
    | negSucc m =>
      change _=nextLiteral (Int.subNatNat n m.succ)
      rw [down]
      cases m with
      | zero => exact (zero_right n).symm
      | succ m => rfl
  | negSucc n =>
    cases b with
    | ofNat m => exact (up m n.succ).symm
    | negSucc m => cases m <;> rfl

theorem commute (a b : Int) : a+b=b+a := by
  cases a with
  | ofNat n =>
    cases b with
    | ofNat m => exact congrArg Int.ofNat (Nat.add_comm n m)
    | negSucc _ => rfl
  | negSucc n =>
    cases b with
    | ofNat _ => rfl
    | negSucc m => exact congrArg (fun k => Int.negSucc k.succ) (Nat.add_comm n m)

private theorem assoc (a b c : Int) : a+b+c=a+(b+c) := by
  refine walk (fun t => a+b+t=a+(b+t)) ?_ ?_ c
  · exact (Int.add_zero _).trans (congrArg (fun t => a+t) (Int.add_zero _).symm)
  · intro t
    dsimp only
    rw [shift_add,shift_add,shift_add]
    exact ⟨congrArg nextLiteral,next_inj⟩

theorem cancel (a : Int) : a+ -a=0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact Int.subNatNat_self _
  | negSucc n => exact Int.subNatNat_self _

theorem remove (a b : Int) : a+(b-a)=b := by
  change a+(b+ -a)=b
  rw [commute b,← assoc,cancel,commute 0,Int.add_zero]

private theorem undo (a b : Int) : (a+b)-a=b := by
  change a+b+ -a=b
  rw [commute a,assoc,cancel,Int.add_zero]

private theorem shift_pos (a : Int) (n : Nat) :
    a*Int.ofNat n.succ=a+a*Int.ofNat n := by
  cases a with
  | ofNat m => exact congrArg Int.ofNat ((Nat.mul_succ _ _).trans (Nat.add_comm _ _))
  | negSucc m =>
    change Int.negOfNat (m.succ*n.succ)=Int.negOfNat m.succ+Int.negOfNat (m.succ*n)
    rw [Nat.mul_succ,Int.negOfNat_add,Nat.add_comm]

private theorem neg_prod (a : Int) (n : Nat) :
    a*(-Int.ofNat n)= -(a*Int.ofNat n) := by
  cases n with
  | zero =>
    change a*0= -(a*0)
    rw [Int.mul_zero]
    rfl
  | succ n =>
    cases a with
    | ofNat m => rfl
    | negSucc m => exact (Int.neg_neg (Int.ofNat (m.succ*n.succ))).symm

private theorem negate_sum (a b : Int) : -(a+b)= -a+ -b := by
  have hz : (a+b)+(-a+ -b)=0 :=
    (assoc (a+b) (-a) (-b)).symm.trans
      ((congrArg (fun t => t+ -b) (undo a b)).trans (cancel b))
  have ht := congrArg (fun t => t-(a+b)) hz
  have h0 : 0-(a+b)= -(a+b) := (commute 0 _).trans (Int.add_zero _)
  exact ((undo (a+b) (-a+ -b)).symm.trans (ht.trans h0)).symm

theorem shift_mul (a b : Int) : a*nextLiteral b=a+a*b := by
  cases b with
  | ofNat n => exact shift_pos a n
  | negSucc n =>
    have hn : nextLiteral (Int.negSucc n)= -Int.ofNat n := by cases n <;> rfl
    rw [hn]
    change a*(-Int.ofNat n)=a+a*(-Int.ofNat n.succ)
    rw [neg_prod,neg_prod,shift_pos]
    rw [negate_sum,← assoc,cancel,commute 0,Int.add_zero]

theorem gap_iff (a b : Int) : (∃ n : Nat, a+(n.succ : Int)=b) ↔ a<b := by
  have align (n : Nat) : a+(n.succ : Int)=(a+1)+(n : Int) :=
    (assoc a 1 (n : Int)).trans (congrArg (fun k => a+k) (commute 1 (n : Int))) |>.symm
  constructor
  · rintro ⟨n,rfl⟩
    change (a+(n.succ : Int)-(a+1)).NonNeg
    rw [align,undo]
    exact .mk _
  · intro h
    obtain ⟨n,hn⟩ := Int.le.dest_sub h
    exact ⟨n,(align n).trans ((congrArg (fun t => (a+1)+t) hn.symm).trans (remove _ _))⟩

theorem nat_gap (a b : Nat) : (∃ n : Nat, (a : Int)+(n.succ : Int)=(b : Int)) ↔ a<b := by
  constructor
  · rintro ⟨n,h⟩
    have he : a+n.succ=b := Int.ofNat_inj.mp h
    exact Nat.le.intro ((Nat.succ_add a n).trans he)
  · intro h
    obtain ⟨n,hn⟩ := Nat.le.dest h
    exact ⟨n,congrArg Int.ofNat ((Nat.succ_add a n).symm.trans hn)⟩

#print axioms shift_add
#print axioms shift_mul
#print axioms cancel
#print axioms remove
#print axioms gap_iff
#print axioms nat_gap
end Concise.NativeIncidenceDiagram.SignedInduction
