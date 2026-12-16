/-- A common base of eleven of the 153 helpers and the logical
    consequence already forced by those historical statements. -/
def baseRules : Prop :=
  six ∧ t040.{0} ∧ t042 ∧ t046.{0} ∧ t050.{0} ∧ t054

def diagEq {A : Type} (x : A) : Prop := x = x

def absorbs (P : Prop) := (P ∧ False) = False ∧ (False ∧ P) = False

def nodes {A B C : Type} (leaf : B → A) (left : A → A → C) (right : C → C → A) :=
  (∀ x, diagEq (leaf x) = diagEq x) ∧
  (∀ x y, diagEq (left x y) = (diagEq x ∧ diagEq y)) ∧
  (∀ x y, diagEq (right x y) = (diagEq x ∧ diagEq y)) ∧
  (∀ x : A, absorbs (diagEq x)) ∧ (∀ x : C, absorbs (diagEq x))

def branches {A B : Type} (f : A → A → B) :=
  ∀ a b c d, (f a b = f c d) = (a=c ∧ b=d)

theorem bothFalse (h : six) : (False ∧ False) = False :=
  (congrArg₂ And (zeroTest h).symm (zeroTest h).symm).trans
    ((boolAnd h.2.1 false false).symm.trans (zeroTest h))

theorem failedPair (h : six) {A : Type} {a b c d : A}
    (ac : absorbs (diagEq a)) (bd : absorbs (diagEq b))
    (no : ¬(a=c ∧ b=d)) : (a=c ∧ b=d) = False := by
  have z := h.2.2.2.2.2.2
  cases splitTruth z (a=c) with
  | inl e =>
    subst c
    exact (congrArg (fun P => diagEq a ∧ P)
      (falsePair h.1 (fun q : b=d => no ⟨rfl,q⟩))).trans ac.1
  | inr ne =>
    refine (congrArg (fun P => P ∧ b=d) (falsePair h.1 ne)).trans ?_
    cases splitTruth z (b=d) with
    | inl e => subst d; exact bd.2
    | inr n =>
      exact (congrArg (fun P => False ∧ P) (falsePair h.1 n)).trans (bothFalse h)

theorem branchRule (h : six) {A B : Type} {f : A → A → B}
    (inj : ∀ a b c d, f a b = f c d → a=c ∧ b=d)
    (diag : ∀ a b, diagEq (f a b) = (diagEq a ∧ diagEq b))
    (absorb : ∀ a : A, absorbs (diagEq a)) : branches f := by
  intro a b c d
  cases splitTruth h.2.2.2.2.2.2 (a=c ∧ b=d) with
  | inl yes =>
    obtain ⟨rfl,rfl⟩ := yes
    exact diag _ _
  | inr no =>
    exact (falsePair h.1 (fun e => no (inj _ _ _ _ e))).trans
      (failedPair h (absorb a) (absorb b) no).symm

theorem leafRule (h : six) {A B : Type} {f : B → A}
    (inj : ∀ a b, f a = f b → a=b)
    (diag : ∀ a, diagEq (f a) = diagEq a) :
    ∀ a b, (f a = f b) = (a=b) := by
  intro a b
  cases splitTruth h.2.2.2.2.2.2 (a=b) with
  | inl e => subst b; exact diag _
  | inr ne => exact (falsePair h.1 (fun e => ne (inj _ _ e))).trans (falsePair h.1 ne).symm

theorem branchForces (h : six) {A B : Type} {f : A → A → B}
    (rule : branches f) {s t : A} (diff : s ≠ t) (a : A) :
    absorbs (diagEq a) := by
  have z := falsePair h.1 diff
  have no : ¬(a=a ∧ s=t) := fun k => diff k.2
  have no' : ¬(s=t ∧ a=a) := fun k => diff k.1
  exact ⟨(congrArg (fun P => a=a ∧ P) z.symm).trans ((rule a s a t).symm.trans
      (falsePair h.1 (fun e => no (Eq.mp (rule _ _ _ _) e)))),
    (congrArg (fun P => P ∧ a=a) z.symm).trans ((rule s a t a).symm.trans
      (falsePair h.1 (fun e => no' (Eq.mp (rule _ _ _ _) e))))⟩

open ProjectiveArithmetic (Construction)

def trees : Prop :=
  nodes Expr.select Expr.join Expr.meet ∧
  nodes Construction.atom Construction.join Construction.meet

theorem treesExact (h : six) :
    trees ↔ t031 ∧ t032 ∧ t033 ∧ t087 ∧ t088 ∧ t089 := by
  constructor
  · rintro ⟨⟨a,b,c,d,e⟩,⟨l,m,n,p,q⟩⟩
    exact ⟨branchRule h (by intro x y z w k; cases k; exact ⟨rfl,rfl⟩) b d,
      branchRule h (by intro x y z w k; cases k; exact ⟨rfl,rfl⟩) c e,
      leafRule h (by intro x y k; cases k; rfl) a,
      leafRule h (by intro x y k; cases k; rfl) l,
      branchRule h (by intro x y z w k; cases k; exact ⟨rfl,rfl⟩) m p,
      branchRule h (by intro x y z w k; cases k; exact ⟨rfl,rfl⟩) n q⟩
  rintro ⟨a,b,c,l,m,n⟩
  let r := Expr.select (fun _ => true)
  let x := Construction.atom .origin
  let y := Construction.atom .calibration
  have nr : r ≠ Expr.join r r := fun e => Nat.noConfusion (congrArg Expr.ctorIdx e)
  have nx : x ≠ y := by
    intro eq
    have bad : ProjectiveArithmetic.Atom.origin = .calibration := Eq.mp (l _ _) eq
    cases bad
  have ny : Construction.join x x ≠ Construction.join y y := fun eq => nx (Eq.mp (m _ _ _ _) eq).1
  have d := branchForces h (f:=Expr.join) a nr
  exact ⟨⟨fun x => c x x, fun x y => a x y x y, fun x y => b x y x y,d,d⟩,
    ⟨fun x => l x x,fun x y => m x y x y,fun x y => n x y x y,
      branchForces h (f:=Construction.join) m nx,
      branchForces h (f:=Construction.meet) n ny⟩⟩

def nilLaw : Prop :=
  ∀ A : Type,
    let R := diagEq ([] : List A)
    R = (R ∧ R) ∧ (Nonempty A → absorbs R)

theorem nilExact (h : six) : nilLaw ↔ t037.{0} := by
  constructor
  · intro n A l r
    cases l with
    | nil =>
      cases r with
      | nil => exact (n A).1
      | cons x t =>
        have z := falsePair h.1 (show x :: t ≠ [] by intro k; cases k)
        exact z.trans ((congrArg (fun P => diagEq ([] : List A) ∧ P) z).trans
          ((n A).2 ⟨x⟩).1).symm
    | cons x t =>
      have z := falsePair h.1 (show x :: t ≠ [] by intro k; cases k)
      have v := falsePair h.1 (show (x :: t) ++ r ≠ [] by intro k; cases k)
      refine v.trans (Eq.symm ((congrArg (fun P => P ∧ r=[]) z).trans ?_))
      cases r with
      | nil => exact ((n A).2 ⟨x⟩).2
      | cons y u =>
        exact (congrArg (fun P => False ∧ P) (falsePair h.1
          (show y :: u ≠ [] by intro k; cases k))).trans (bothFalse h)
  intro law A
  refine ⟨@law A [] [],?_⟩
  rintro ⟨x⟩
  have z := falsePair h.1 (show [x] ≠ [] by intro k; cases k)
  exact ⟨(congrArg (fun P => diagEq ([] : List A) ∧ P) z.symm).trans
    ((@law A [] [x]).symm.trans z),
    (congrArg (fun P => P ∧ diagEq ([] : List A)) z.symm).trans
    ((@law A [x] []).symm.trans z)⟩

def zeroLaw : Prop :=
  ∀ (A : Type) [MulZeroClass A] [NoZeroDivisors A],
    let R := diagEq (0:A)
    R = (R ∨ R)

theorem zeroExact (h : baseRules) : zeroLaw ↔ t079.{0} := by
  have app : t040.{0} := h.2.1
  have nil : t045.{0} := h.1.2.2.2.1
  have one : t046.{0} := h.2.2.2.1
  have split := splitTruth h.1.2.2.2.2.2.2
  have z : t001.{0} := h.1.1
  constructor
  · intro law A _ _ a b
    cases split (a=0) with
    | inl ea =>
      subst a
      refine (congrArg (fun x : A => x=0) (MulZeroClass.zero_mul b)).trans ?_
      cases split (b=0) with
      | inl eb => subst b; exact law A
      | inr eb =>
        exact ((congrArg (fun P => (0:A)=0 ∨ P) (falsePair z eb)).trans
          (rightFalse app nil one 0 0)).symm
    | inr ea =>
      cases split (b=0) with
      | inl eb =>
        subst b
        exact (congrArg (fun x : A => x=0) (MulZeroClass.mul_zero a)).trans
          ((congrArg (fun P => P ∨ (0:A)=0) (falsePair z ea)).trans
            (leftFalse app nil one 0 0)).symm
      | inr eb =>
        have no : a*b ≠ 0 := fun e => (NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero e).elim ea eb
        exact (falsePair z no).trans ((congrArg (fun P => P ∨ b=0) (falsePair z ea)).trans
          ((leftFalse app nil one _ _).trans (falsePair z eb))).symm
  intro law A m n
  exact (congrArg (fun x : A => x=0) (MulZeroClass.zero_mul 0)).symm.trans
    (@law A m n 0 0)

theorem natOr (law : zeroLaw) (j : Nat) :
    diagEq j = (diagEq j ∨ diagEq j) := by
  let m : MulZeroClass Nat := {
    mul := fun a b => if a = j then j else b
    zero := j
    zero_mul := fun a => if_pos rfl
    mul_zero := fun a => by
      cases Nat.decEq a j with
      | isTrue h => exact if_pos h
      | isFalse h => exact if_neg h }
  have nz : @NoZeroDivisors Nat m.toMul m.toZero := by
    refine @NoZeroDivisors.mk Nat m.toMul m.toZero ?_
    intro a b k
    change (if a=j then j else b) = j at k
    cases Nat.decEq a j with
    | isTrue h => exact .inl h
    | isFalse h => exact .inr ((if_neg h).symm.trans k)
  exact @law Nat m nz

open ConstructiveScope (removeRegister member mem_removeRegister not_member_iff)

theorem listTag (h : baseRules) (law : zeroLaw) (j : Nat) (xs : List Nat) :
    (j ∈ xs) = diagEq j ∨ (j ∈ xs) = False := by
  have app : t040.{0} := h.2.1
  have nil : t045.{0} := h.1.2.2.2.1
  have one : t046.{0} := h.2.2.2.1
  have split := splitTruth h.1.2.2.2.2.2.2
  have z : t001.{0} := h.1.1
  induction xs with
  | nil => exact .inr (@nil Nat j)
  | cons i xs ih =>
    have start : (j ∈ i :: xs) = (j=i ∨ j ∈ xs) :=
      (@app Nat j [i] xs).trans (congrArg (fun P => P ∨ j ∈ xs) (@one Nat j i))
    cases split (j=i) with
    | inl e =>
      subst i
      apply Or.inl
      cases ih with
      | inl k => exact start.trans ((congrArg (fun P => j=j ∨ P) k).trans (natOr law j).symm)
      | inr k => exact start.trans ((congrArg (fun P => j=j ∨ P) k).trans
          (rightFalse app nil one j j))
    | inr ne =>
      have v := start.trans (congrArg (fun P => P ∨ j ∈ xs) (falsePair z ne))
      cases ih with
      | inl k => exact .inl (v.trans ((congrArg (fun P => False ∨ P) k).trans
          (leftFalse app nil one j j)))
      | inr k =>
        exact .inr (v.trans ((congrArg (fun P => False ∨ P)
          (k.trans (zeroTest h.1).symm)).trans
          ((leftFalse app nil one false true).trans (zeroTest h.1))))

theorem tagYes (h : baseRules) (law : zeroLaw) {j : Nat} {xs : List Nat} (m : j ∈ xs) :
    (j ∈ xs) = diagEq j :=
  (listTag h law j xs).elim id (fun e => (Eq.mp e m).elim)

theorem tagNo (h : baseRules) (law : zeroLaw) {j : Nat} {xs : List Nat} (m : j ∉ xs) :
    (j ∈ xs) = False :=
  (listTag h law j xs).elim (fun e => (m (Eq.mpr e rfl)).elim) id

def natLaw : Prop :=
  ∀ j : Nat,
    let R := diagEq j
    (¬R) = False ∧ (False ∧ R) = False ∧ ((true=true) ∧ R) = R

theorem falseBit (h : six) : (false=false) = (true=true) := by
  let x : Expr := .select (fun _ => false)
  let ρ : Nat → Nat := fun _ => 0
  have e : (¬(0:Nat)=1) = (false=false) := h.2.1 x 0 false ρ
  have z : ((0:Nat)=1) = False := falsePair h.1 (by intro eq; cases eq)
  exact e.symm.trans ((congrArg Not z).trans (topTest h))

theorem bitTag (h : baseRules) (law : zeroLaw) (n : natLaw) : t043 := by
  intro j xs
  cases splitTruth h.1.2.2.2.2.2.2 (j ∈ xs) with
  | inl m =>
    have impossible := falsePair h.1.1 (fun e : member j xs = false =>
      (not_member_iff j xs).mp e m)
    exact impossible.trans ((congrArg Not (tagYes h law m)).trans (n j).1).symm
  | inr m =>
    exact (congrArg (fun b => b=false) ((not_member_iff j xs).mpr m)).trans
      ((falseBit h.1).trans ((congrArg Not (tagNo h law m)).trans (topTest h.1)).symm)

theorem removeTag (h : baseRules) (law : zeroLaw) (n : natLaw) : t039 := by
  intro i j xs
  have miss := mem_removeRegister i j xs
  have p := (n j).2
  have split := splitTruth h.1.2.2.2.2.2.2
  have ok : ((true=true) ∧ False) = False :=
    (congrArg (fun P => (true=true) ∧ P) (zeroTest h.1).symm).trans
      ((boolAnd h.1.2.1 true false).symm.trans (zeroTest h.1))
  cases split (j=i) with
  | inl a =>
    subst i
    have no : j ∉ removeRegister j xs := fun v => (miss.mp v).1 rfl
    refine (tagNo h law no).trans (Eq.symm
      ((congrArg (fun P => P ∧ j ∈ xs) (n j).1).trans ?_))
    cases listTag h law j xs with
    | inl k => exact (congrArg (fun P => False ∧ P) k).trans p.1
    | inr k => exact (congrArg (fun P => False ∧ P) k).trans (bothFalse h.1)
  | inr a =>
    have t := (congrArg Not (falsePair h.1.1 a)).trans (topTest h.1)
    cases split (j ∈ xs) with
    | inl m =>
      exact (tagYes h law (miss.mpr ⟨a,m⟩)).trans
        ((congrArg₂ And t (tagYes h law m)).trans p.2).symm
    | inr m =>
      exact (tagNo h law (show j ∉ removeRegister i xs from fun v => m (miss.mp v).2)).trans
        ((congrArg₂ And t (tagNo h law m)).trans ok).symm

theorem natExact (h : baseRules) (law : zeroLaw) :
    natLaw ↔ t039 ∧ t043 := by
  refine ⟨fun n => ⟨removeTag h law n,bitTag h law n⟩,?_⟩
  rintro ⟨a,b⟩ j
  have m : j ∈ [j] := .head _
  have e := tagYes h law m
  have u := (congrArg Not e.symm).trans ((b j [j]).symm.trans (falsePair h.1.1
    (fun q => (not_member_iff j [j]).mp q m)))
  have no : j ∉ removeRegister j [j] := fun v => ((mem_removeRegister _ _ _).mp v).1 rfl
  have diff : j ≠ j.succ := fun k => Nat.succ_ne_self j k.symm
  have t := (congrArg Not (falsePair h.1.1 diff)).trans (topTest h.1)
  have yes := (mem_removeRegister j.succ j [j]).mpr ⟨diff,m⟩
  exact ⟨u,(congrArg₂ And u e).symm.trans ((a j j [j]).symm.trans (tagNo h law no)),
    (congrArg₂ And t e).symm.trans ((a j.succ j [j]).symm.trans (tagYes h law yes))⟩

def diagonals : Prop := trees ∧ nilLaw ∧ zeroLaw ∧ natLaw

theorem diagonalExact :
    (baseRules ∧ diagonals) ↔ filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual := by
  refine Iff.trans ?_ logical
  constructor
  · rintro ⟨h,t,l,z,j⟩
    obtain ⟨a,b,c,p,q,r⟩ := (treesExact h.1).mp t
    obtain ⟨m,n⟩ := (natExact h z).mp j
    have v : t079.{0} := (zeroExact h).mp z
    have w : t037.{0} := (nilExact h.1).mp l
    obtain ⟨⟨zero,pol,all,nil,ext,test,d⟩,app,neg,one,i,s⟩ := h
    exact ⟨zero,a,b,c,pol,all,w,m,app,neg,n,nil,one,ext,test,i,s,v,p,q,r,d⟩
  rintro ⟨zero,a,b,c,pol,all,w,m,app,neg,n,nil,one,ext,test,i,s,v,p,q,r,d⟩
  have h : baseRules := ⟨⟨zero,pol,all,nil,ext,test,d⟩,app,neg,one,i,s⟩
  have z := (zeroExact h).mpr v
  exact ⟨h,(treesExact h.1).mpr ⟨a,b,c,p,q,r⟩,(nilExact h.1).mpr w,z,
    (natExact h z).mpr ⟨m,n⟩⟩

/-- This concerns self-comparisons in small types, not arbitrary
    logically equivalent propositions. -/
def commonValue : Prop :=
  ∀ {A : Type} (x : A), diagEq x = (true=true)

theorem commonAnd (s : six) (c : commonValue) {A B C : Type}
    (a : A) (b : B) (z : C) :
    diagEq z = (diagEq a ∧ diagEq b) :=
  (c z).trans ((boolAnd s.2.1 true true).trans (congrArg₂ And (c a).symm (c b).symm))

theorem commonAbsorbs (s : six) (c : commonValue) {A : Type}
    (a : A) : absorbs (diagEq a) :=
  ⟨(congrArg₂ And (c a) (zeroTest s).symm).trans
    ((boolAnd s.2.1 true false).symm.trans (zeroTest s)),
    (congrArg₂ And (zeroTest s).symm (c a)).trans
    ((boolAnd s.2.1 false true).symm.trans (zeroTest s))⟩

theorem commonNodes (s : six) (c : commonValue)
    {A B C : Type} (leaf : B → A) (l : A → A → C) (r : C → C → A) :
    nodes leaf l r :=
  ⟨fun x => (c _).trans (c x).symm,fun x y => commonAnd s c x y _,
    fun x y => commonAnd s c x y _,commonAbsorbs s c,commonAbsorbs s c⟩

theorem commonDiagonals (s : six) (c : commonValue) : diagonals := by
  refine ⟨⟨commonNodes s c _ _ _,commonNodes s c _ _ _⟩,
    fun A => ⟨commonAnd s c _ _ _,fun _ => commonAbsorbs s c _⟩,?_,?_⟩
  · intro A _ _
    let t : Expr := .select (fun _ => true)
    let ρ : Nat → Nat := fun _ => 0
    have k : (true=true) = (true=true ∨ true=true) :=
      (s.2.1 (.join t t) 0 true ρ).symm.trans (congrArg₂ Or (s.2.1 t 0 true ρ) (s.2.1 t 0 true ρ))
    exact (c (0:A)).trans (k.trans (congrArg₂ Or (c _).symm (c _).symm))
  intro j
  have k : (¬(true=true)) = False :=
    (congrArg Not (canonBool s true).symm).trans ((fixedNot s _).symm.trans
      (codeNeg s (fun no => no rfl)))
  exact ⟨(congrArg Not (c j)).trans k,(commonAbsorbs s c j).2,
    (commonAnd s c true j j).symm⟩

theorem underCommon (c : commonValue) :
    baseRules ↔ filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual :=
  ⟨fun h => diagonalExact.mp ⟨h,commonDiagonals h.1 c⟩,
    fun h => (diagonalExact.mpr h).1⟩

theorem fixedEquality (s : six) :
    commonValue ↔ ∀ {A : Type} (x y : A), codeTruth (x=y) = (x=y) := by
  constructor
  · intro c A x y
    cases splitTruth s.2.2.2.2.2.2 (x=y) with
    | inl eq =>
      subst y
      exact (codePos s rfl).trans (c x).symm
    | inr ne => exact (codeNeg s ne).trans (falsePair s.1 ne).symm
  intro all A x
  exact (all x x).symm.trans (codePos s rfl)

theorem equalityPresentation (s : six) (c : commonValue) :
    identify ↔ ∀ P : Prop, ∃ (A : Type) (x y : A), P = (x=y) := by
  refine ⟨?_,?_⟩
  · intro e P
    obtain ⟨b,eq⟩ := (classifyTruth s P).mp ((fixedTruth s).mp e P)
    exact ⟨Bool,b,true,eq⟩
  intro a
  apply (fixedTruth s).mpr
  intro P
  obtain ⟨A,x,y,rfl⟩ := a P
  exact (fixedEquality s).mp c x y

