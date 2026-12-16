def r1 : Prop := oldType% Concise.CrossPole.crossPole_eq_zero_iff._simp_1_2
def r2 : Prop := oldType% Concise.FrameCompletionExtension.auxiliaryFrame_general_position._simp_1_8
def r3 : Prop := oldType% Concise.ProjectiveArithmetic.add_valid._simp_1_32
def r4 : Prop := oldType% Concise.ProjectiveArithmetic.frame_domains._simp_1_5
def r5 : Prop := oldType% Concise.ProjectiveArithmetic.mul_valid._simp_1_33
def r6 : Prop := oldType% Concise.ProjectiveArithmetic.neg_valid._simp_1_31
def r7 : Prop := oldType% Concise.ProjectiveArithmetic.sub_valid._simp_1_33
def r8 : Prop := oldType% Concise.ProjectiveReciprocal.division_valid._simp_1_7
def r9 : Prop := oldType% Concise.ProjectiveReciprocal.reciprocal_valid._simp_1_7

def nine : Prop := r1 ∧ r2.{u} ∧ r3.{u} ∧ r4.{u} ∧ r5.{u} ∧
  r6.{u} ∧ r7.{u} ∧ r8.{u} ∧ r9.{u}

theorem vectorFrom (fn : t047.{1,u+1}) (split : r1) : r3.{u} := by
  intro A n inst v x
  exact (@fn _ _ (Matrix.vecCons x v) 0).trans
    ((@split n _).trans (congrArg (And (x=0)) (@fn (Fin n) (fun _ => A) v 0).symm))

theorem negativeFrom (z : t001.{u}) (d : eliminate) : r2.{u} := by
  intro A inst a
  have zero : -(0:A) = 0 := SubtractionMonoid.neg_eq_of_add 0 0 (AddZeroClass.zero_add _)
  apply congrArg Not
  cases splitTruth d (a=0) with
  | inl yes => exact congrArg (fun q : A => q=0) ((congrArg Neg.neg yes).trans (zero.trans yes.symm))
  | inr no =>
    have nz : -a ≠ 0 := fun eq => no ((InvolutiveNeg.neg_neg a).symm.trans
      ((congrArg Neg.neg eq).trans zero))
    exact (falsePair z nz).trans (falsePair z no).symm

theorem nineExact (z : t001.{u}) (fn : t047.{1,u+1}) (d : eliminate) :
    nine.{u} ↔ r1 := by
  refine ⟨fun tests => tests.1,?_⟩
  intro split
  have v : r3.{u} := vectorFrom fn split
  exact ⟨split,negativeFrom z d,v,v,v,v,v,v,v⟩

/-- The tail length is zero or one. No finite quantifier split is used. -/
def shortVector : Prop :=
  ∀ (A : Type u) [Zero A] (n : Nat), (n=0 ∨ n=1) →
    ∀ (v : Fin n → A) (x : A), (Matrix.vecCons x v = 0) = (x=0 ∧ v=0)

theorem vectorLabel (z : t001.{u}) (k : t036.{1}) (fn : t047.{1,u+1})
    (d : eliminate) {A : Type u} [Zero A] {m n : Nat}
    {v : Fin (m+1) → A} {w : Fin (n+1) → A} (e : v=0 ↔ w=0) :
    (v=0) = (w=0) := by
  cases splitTruth d (v=0) with
  | inr no => exact (falsePair z no).trans (falsePair z (fun a => no (e.mpr a))).symm
  | inl yes =>
    have other := e.mp yes
    subst v
    subst w
    have label (i : Nat) : ((0 : Fin (i+1) → A) = 0) = ((0:A)=0) :=
      (@fn (Fin (i+1)) (fun _ => A) 0 0).trans (@k ((0:A)=0) (Fin (i+1)) ⟨0⟩)
    exact (label m).trans (label n).symm

theorem consMeaning (fn : t047.{1,u+1}) {A : Type u} [Zero A]
    {n : Nat} (v : Fin n → A) (x : A) :
    Matrix.vecCons x v = 0 ↔ x=0 ∧ v=0 := by
  constructor
  · intro eq
    exact ⟨congrFun eq 0,Eq.mpr (@fn _ _ v 0) (fun i => congrFun eq i.succ)⟩
  rintro ⟨rfl,rfl⟩
  apply Eq.mpr (@fn _ _ _ _)
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ _ => rfl

theorem shortExact (z : t001.{u}) (k : t036.{1}) (fn : t047.{1,u+1}) (d : eliminate) :
    r3.{u} ↔ shortVector.{u} := by
  constructor
  · exact fun law A inst n _ v x => @law A n inst v x
  intro law A n inst v x
  cases n with
  | zero => exact law A 0 (.inl rfl) v x
  | succ n =>
    have sample : ∃ w : Fin 1 → A, v=0 ↔ w=0 := by
      cases splitTruth d (v=0) with
      | inl yes => exact ⟨0,fun _ => rfl,fun _ => yes⟩
      | inr no =>
        have nz : ∃ i, v i ≠ 0 := by
          refine d _ (fun none => no (Eq.mpr (@fn _ _ v 0) ?_))
          intro i
          exact d _ (fun h => none ⟨i,h⟩)
        obtain ⟨i,hi⟩ := nz
        exact ⟨fun _ => v i,fun eq => (no eq).elim,fun eq => (hi (congrFun eq 0)).elim⟩
    obtain ⟨w,e⟩ := sample
    have both := (consMeaning fn v x).trans
      ((and_congr Iff.rfl e).trans (consMeaning fn w x).symm)
    exact (vectorLabel z k fn d both).trans ((law A 1 (.inr rfl) w x).trans
      (congrArg (And (x=0)) (vectorLabel z k fn d e).symm))

def splitCase (n : Nat) (P : Fin (n+1) → Prop) : Prop :=
  (∀ i, P i) = (P 0 ∧ ∀ i : Fin n, P i.succ)

def pairSplit : Prop := ∀ P, splitCase 1 P

/-- Short rows, rows outside literal equality and nonuniform
    successful rows are the only tests retained. -/
def thinFinite : Prop :=
  ∀ n, ∀ P : Fin (n+1) → Prop,
    (n=0 ∨ n=1 ∨ (∃ i, ¬ representable (P i)) ∨
      ((∀ i, P i) ∧ ∃ i j, P i ≠ P j)) → splitCase n P

theorem succCover {n : Nat} {xs : List (Fin n)} {i : Fin n} (h : i ∈ xs) :
    i.succ ∈ xs.map Fin.succ := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem finiteCover (n : Nat) : ∃ xs : List (Fin n), ∀ i, i ∈ xs := by
  induction n with
  | zero => exact ⟨[],fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨xs,h⟩ := ih
    refine ⟨0 :: xs.map Fin.succ,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact .head _
    | succ j => exact .tail _ (succCover (h j))

theorem finiteForm (z : t001.{0}) (k : t036.{1}) (u : t047.{1,1}) (d : eliminate)
    {n : Nat} {P : Fin n → Prop} (h : ∀ i, representable (P i)) :
    representable (∀ i, P i) := by
  obtain ⟨xs,c⟩ := finiteCover n
  exact (equalityLabel z d).mpr (finiteEquality z k u d P xs
    (fun i _ => (equalityLabel z d).mp (h i)) (fun i no => (no (c i)).elim))

theorem failedForm {P : Prop} (r : representable P) (no : ¬P) : P = False := by
  refine r.resolve_left ?_
  rintro ⟨B,x,e⟩
  exact no (Eq.mpr e rfl)

theorem finitePair (z : t001.{0}) (k : t036.{1}) (u : t047.{1,1}) (d : eliminate)
    (s : pairSplit) {P Q : Prop} (p : representable P) (q : representable Q) :
    representable (P ∧ Q) := by
  let word (i : Fin 2) := Nat.rec (motive := fun _ => Prop) P (fun _ _ => Q) i.val
  have h : ∀ i, representable (word i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact p
    | succ j => exact q
  have e : (∀ i, word i) = (P ∧ Q) :=
    (s word).trans (congrArg (And P) (@k Q (Fin 1) ⟨0⟩))
  exact Eq.mp (congrArg representable e) (finiteForm z k u d h)

theorem uniformSplit (k : t036.{1}) (u : t047.{1,1}) (s : pairSplit)
    {n : Nat} {P : Fin (n+1+1) → Prop} (h : ∀ i, P i = P 0) :
    splitCase (n+1) P := by
  let R := P 0
  have twice : R = (R ∧ R) :=
    (@k R (Fin 2) ⟨0⟩).symm.trans ((s (fun _ => R)).trans
      (congrArg (And R) (@k R (Fin 1) ⟨0⟩)))
  have constant {m : Nat} (f : Fin (m+1) → Prop) (all : ∀ i, f i = R) :
      (∀ i, f i) = R :=
    (congrArg (fun g : Fin (m+1) → Prop => ∀ i, g i) (ruleExt u all)).trans
      (@k R (Fin (m+1)) ⟨0⟩)
  exact (constant P h).trans (twice.trans (congrArg (And R)
    (constant (fun i : Fin (n+1) => P i.succ) (fun i => h i.succ)).symm))

theorem splitExact (z : t001.{0}) (k : t036.{1}) (u : t047.{1,1}) (d : eliminate) :
    r1 ↔ thinFinite := by
  refine ⟨fun s n P _ => @s n P,?_⟩
  intro test n P
  have s : pairSplit := fun q => test 1 q (.inr (.inl rfl))
  cases n with
  | zero => exact test 0 P (.inl rfl)
  | succ n =>
    cases splitTruth d (∃ i, ¬ representable (P i)) with
    | inl out => exact test _ P (.inr (.inr (.inl out)))
    | inr inside =>
      have r : ∀ i, representable (P i) := fun i => d _ (fun no => inside ⟨i,no⟩)
      cases splitTruth d (∀ i, P i) with
      | inl yes =>
        cases splitTruth d (∃ i j, P i ≠ P j) with
        | inl mix => exact test _ P (.inr (.inr (.inr ⟨yes,mix⟩)))
        | inr same => exact uniformSplit k u s (fun i => d _ (fun no => same ⟨i,0,no⟩))
      | inr no =>
        have rt : representable (∀ i : Fin (n+1), P i.succ) :=
          finiteForm z k u d (fun i => r i.succ)
        refine (failedForm (finiteForm z k u d r) no).trans
          (failedForm (finitePair z k u d s (r 0) rt) ?_).symm
        intro all
        apply no
        intro i
        cases i using Fin.cases with
        | zero => exact all.1
        | succ j => exact all.2 j

/-- Constant tails of length one already control every repeated
    diagonal and both orders of false absorption. -/
def twoSlot : Prop :=
  ∀ (A : Type) [Zero A] (x y : A),
    (Matrix.vecCons x (fun _ : Fin 1 => y) = 0) = (x=0 ∧ (fun _ : Fin 1 => y) = 0)

theorem slotOf (h : r3.{0}) : twoSlot :=
  fun A i x y => @h A 1 i (fun _ => y) x

theorem slotPair (k : t036.{1}) (u : t047.{1,1}) (s : twoSlot)
    {A : Type} (x y a : A) :
    (Matrix.vecCons x (fun _ : Fin 1 => y) = fun _ => a) = (x=a ∧ y=a) := by
  letI : Zero A := ⟨a⟩
  exact (s A x y).trans (congrArg (And (x=a))
    ((@u (Fin 1) (fun _ => A) (fun _ => y) 0).trans (@k (y=a) (Fin 1) ⟨0⟩)))

theorem slotRepeat (k : t036.{1}) (u : t047.{1,1}) (s : twoSlot)
    {A : Type} (a : A) : diagEq a = (diagEq a ∧ diagEq a) := by
  have e := slotPair k u s a a a
  have eq := Eq.mpr e ⟨rfl,rfl⟩
  have left := (@u (Fin 2) (fun _ => A) (fun _ => a) (fun _ => a)).trans
    (@k (a=a) (Fin 2) ⟨0⟩)
  exact left.symm.trans ((congrArg (fun v => v=(fun _ : Fin 2 => a)) eq.symm).trans e)

theorem slotFalse (z : t001.{0}) (k : t036.{1}) (u : t047.{1,1}) (s : twoSlot)
    {A : Type} {a b : A} (h : b≠a) : absorbs (diagEq a) := by
  have no := falsePair z h
  have f (x y : A) (bad : ¬(x=a ∧ y=a)) : (x=a ∧ y=a) = False :=
    (slotPair k u s x y a).symm.trans
      (falsePair z (fun e => bad (Eq.mp (slotPair k u s x y a) e)))
  exact ⟨(congrArg (And (a=a)) no.symm).trans (f a b (fun w => h w.2)),
    (congrArg (fun P => P ∧ a=a) no.symm).trans (f b a (fun w => h w.1))⟩

theorem slotNil (z : t001.{0}) (k : t036.{1}) (u : t047.{1,1}) (s : twoSlot) :
    nilLaw := by
  intro A
  refine ⟨slotRepeat k u s _,?_⟩
  rintro ⟨a⟩
  exact slotFalse z k u s (show [a]≠[] by intro e; cases e)

theorem slotAtoms (z : t001.{0}) (k : t036.{1}) (u : t047.{1,1}) (s : twoSlot) :
    ∀ a : Atom, absorbs (diagEq a) := by
  intro a
  cases a with
  | origin => exact slotFalse z k u s (b:=Atom.calibration) (by intro e; cases e)
  | _ => exact slotFalse z k u s (b:=Atom.origin) (by intro e; cases e)

def natEnds : Prop :=
  ∀ j : Nat, (¬diagEq j) = False ∧ ((true=true) ∧ diagEq j) = diagEq j

theorem slotNatural (z : t001.{0}) (k : t036.{1}) (u : t047.{1,1}) (s : twoSlot) :
    natLaw ↔ natEnds := by
  refine ⟨fun n j => ⟨(n j).1,(n j).2.2⟩,?_⟩
  intro n j
  exact ⟨(n j).1,(slotFalse z k u s (Nat.succ_ne_self j)).2,(n j).2⟩

/-- This is the joint boundary at the same small universe as the
    163-entry inventory. Each new polymorphic type is also checked
    independently with its original universe parameter. -/
def diagonalRemainder : Prop :=
  controls ∧ positiveSections ∧ mixedLabels ∧
  anchors ∧ proofRule ∧ emptySections ∧ languageRows ∧ arrows ∧
  neutral ∧ longRuns ∧ (∀ x : Expr, diagEq x = (true=true)) ∧
  (∀ {k : Kind} (t : Construction k), diagEq t = leafTest t) ∧
  zeroLaw ∧ natEnds ∧ thinFinite

theorem combinedExact :
    (five ∧ diagonalRemainder) ↔
    (filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual) ∧ nine.{0} := by
  refine Iff.trans ?_ (and_congr languageExact Iff.rfl)
  constructor
  · rintro ⟨⟨k,g,nil,step,assoc⟩,w,p,m,a,r,em,rows,ar,nt,l,e,test,z,n,bound⟩
    obtain ⟨q,u,d⟩ := (sectionExact k).mpr ⟨w,p,m⟩
    have split : r1 := (splitExact q k u d).mpr bound
    have slot := slotOf (vectorFrom u split)
    exact ⟨⟨⟨k,g,nil,step,assoc⟩,w,p,m,a,r,em,rows,ar,nt,l,e,slotAtoms q k u slot,
      test,slotNil q k u slot,z,(slotNatural q k u slot).mpr n⟩,
      (nineExact q u d).mpr split⟩
  rintro ⟨⟨⟨k,g,nil,step,assoc⟩,w,p,m,a,r,em,rows,ar,nt,l,e,_,test,_,z,n⟩,laws⟩
  obtain ⟨q,u,d⟩ := (sectionExact k).mpr ⟨w,p,m⟩
  exact ⟨⟨k,g,nil,step,assoc⟩,w,p,m,a,r,em,rows,ar,nt,l,e,test,z,
    fun j => ⟨(n j).1,(n j).2.2⟩,(splitExact q k u d).mp laws.1⟩
