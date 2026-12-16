/-- The eight statements shared by the two reductions. -/
def eight : Prop :=
  t001.{0} ∧ t036.{1} ∧ t040.{0} ∧ t042 ∧ t045.{0} ∧ t046.{0} ∧
  t047.{1,1} ∧ t054

def samples : Prop :=
  diagEq (1 : Nat) = diagEq true ∧ diagEq false = diagEq true ∧
  ∀ b : Bool, (False → b = true) = diagEq true

def emptySections : Prop :=
  ∀ A : Type, (A → False) → diagEq (fun _ : A => true) = diagEq true

theorem samplesOf (s : six) : samples := by
  let a : Expr := .select (fun _ => true)
  let ρ : Nat → Nat := fun _ => 0
  refine ⟨s.2.1 a 0 true ρ,falseBit s,?_⟩
  intro b
  have q : (true=true) = (∀ x ∈ ([] : List Unit), b=true) :=
    @s.2.2.2.2.2.1 Unit (fun _ => b) []
  have p : (∀ x ∈ ([] : List Unit), b=true) = (∀ _ : Unit, False → b=true) :=
    points s (fun x => congrArg (fun P : Prop => P → b=true) (@s.2.2.2.1 Unit x))
  exact ((q.trans p).trans (@s.2.2.1 _ Unit ⟨()⟩)).symm

theorem emptySectionsOf (s : six) : emptySections := by
  intro A _
  let f := fun _ : A => true
  exact (@s.2.2.2.2.1 A (fun _ => Bool) f f).trans
    ((congrArg (fun P : Prop => ∀ _ : A, P) (topTest s).symm).trans (allEmpty s A))

/-- The constant section over an inhabited domain is already handled by
    constant quantification. Only the empty case uses emptySections. -/
theorem sectionTest (k : t036.{1}) (u : t047.{1,1}) (d : eliminate) :
    emptySections ↔ ∀ A : Type, (∀ _ : A, true=true) = (true=true) := by
  constructor
  · intro empty A
    cases splitTruth d (Nonempty A) with
    | inl a => exact @k _ A a
    | inr n =>
      let f := fun _ : A => true
      exact (@u A (fun _ => Bool) f f).symm.trans (empty A (fun a => n ⟨a⟩))
  intro h A _
  let f := fun _ : A => true
  exact (@u A (fun _ => Bool) f f).trans (h A)

/-- The two ordinary truth values suffice for the certificate induction.
    The true disjunction case uses the zero law at the natural number one. -/
theorem unionBits (z : t001.{0}) (app : t040.{0}) (nil : t045.{0}) (one : t046.{0})
    (law : zeroLaw) (s : samples) (a b : Bool) :
    ((a || b) = true) = (a = true ∨ b = true) := by
  have ft := falsePair z (show false ≠ true by intro k; cases k)
  cases a with
  | false =>
    exact ((congrArg (fun P => P ∨ b=true) ft).trans (leftFalse app nil one b true)).symm
  | true =>
    cases b with
    | false =>
      exact ((congrArg (fun P => true=true ∨ P) ft).trans (rightFalse app nil one true true)).symm
    | true => exact s.1.symm.trans ((natOr law 1).trans (congrArg₂ Or s.1 s.1))

theorem flipBit (z : t001.{0}) (n : (¬(true=true)) = False) (s : samples) (a : Bool) :
    (¬a=true) = ((!a)=true) := by
  have ft := falsePair z (show false ≠ true by intro k; cases k)
  cases a with
  | false =>
    exact (congrArg Not ft).trans
      ((congrArg (fun P : Prop => False → P) ft.symm).trans (s.2.2 false))
  | true => exact n.trans ft.symm

theorem otherBit (z : t001.{0}) (s : samples) (a : Bool) :
    (a=false) = ((!a)=true) := by
  cases a with
  | false => exact s.2.1
  | true =>
    exact (falsePair z (show true ≠ false by intro k; cases k)).trans
      (falsePair z (show false ≠ true by intro k; cases k)).symm

theorem meetBits (z : t001.{0}) (app : t040.{0}) (neg : t042) (nil : t045.{0})
    (one : t046.{0}) (law : zeroLaw) (n : (¬(true=true)) = False) (s : samples) (a b : Bool) :
    ((a && b) = true) = (a = true ∧ b = true) := by
  have k := (flipBit z n s ((!a) || (!b))).symm.trans
    ((congrArg Not (unionBits z app nil one law s (!a) (!b))).trans
      ((@neg _ _).trans (congrArg₂ And (flipBit z n s (!a)) (flipBit z n s (!b)))))
  cases a <;> cases b <;> exact k

theorem polarityFrom (z : t001.{0}) (app : t040.{0}) (neg : t042) (nil : t045.{0})
    (one : t046.{0}) (law : zeroLaw) (n : (¬(true=true)) = False) (s : samples) : t034 := by
  have pos (a : Bool) : (a.toNat = (1:Nat)) = (a=true) := by
    cases a with
    | true => exact s.1
    | false =>
      exact (falsePair z (show (0:Nat) ≠ 1 by intro k; cases k)).trans
        (falsePair z (show false ≠ true by intro k; cases k)).symm
  have u := unionBits z app nil one law s
  have m := meetBits z app neg nil one law n s
  have f := otherBit z s
  have um (a b : Bool) : ((a || b)=false) = (a=false ∧ b=false) := by
    refine (f _).trans (Eq.trans ?_ (congrArg₂ And (f a).symm (f b).symm))
    have k := m (!a) (!b)
    cases a <;> cases b <;> exact k
  have mu (a b : Bool) : ((a && b)=false) = (a=false ∨ b=false) := by
    refine (f _).trans (Eq.trans ?_ (congrArg₂ Or (f a).symm (f b).symm))
    have k := u (!a) (!b)
    cases a <;> cases b <;> exact k
  intro a i flag ρ
  induction a generalizing flag with
  | select p =>
    cases flag with
    | true => exact pos (p i)
    | false => exact (congrArg Not (pos (p i))).trans ((flipBit z n s _).trans (f _).symm)
  | join a b x y =>
    cases flag with
    | true => exact (congrArg₂ Or (x true) (y true)).trans (u _ _).symm
    | false => exact (congrArg₂ And (x false) (y false)).trans (um _ _).symm
  | meet a b x y =>
    cases flag with
    | true => exact (congrArg₂ And (x true) (y true)).trans (m _ _).symm
    | false => exact (congrArg₂ Or (x false) (y false)).trans (mu _ _).symm

theorem vacantBit (k : t036.{1}) (nil : t045.{0}) (u : t047.{1,1})
    (a : t048.{0}) (b : Bool) : (False → b=true) = diagEq true := by
  refine (@k _ Unit ⟨()⟩).symm.trans ?_
  refine Eq.trans ?_ (@a Unit (fun _ => b) []).symm
  apply congrArg (fun h : Unit → Prop => ∀ x, h x)
  apply ruleExt u
  intro x
  exact congrArg (fun P : Prop => P → b=true) (@nil Unit x).symm

def anchors : Prop := diagEq (1 : Nat) = diagEq true ∧ diagEq false = diagEq true

theorem anchorTest (h : eight) (d : eliminate) (law : zeroLaw) (n : natLaw)
    (a : t048.{0}) : anchors ↔ t034 := by
  obtain ⟨z,k,app,neg,nil,one,u,_⟩ := h
  constructor
  · intro b
    exact polarityFrom z app neg nil one law
      ((congrArg Not b.1.symm).trans (n 1).1) ⟨b.1,b.2,vacantBit k nil u a⟩
  intro p
  have s := samplesOf ⟨z,p,k,nil,u,a,d⟩
  exact ⟨s.1,s.2.1⟩

/-- At the pinned universe, the argument of the restricted universal rule
    is a proof. Proof irrelevance makes both predicates constant. -/
def proofRule : Prop :=
  ∀ (A : Prop) (a : A) (P Q : Prop),
    (A → (a=a ∨ Q) → P) = (P ∧ (A → Q → P))

theorem proofExact : proofRule ↔ t050.{0} := by
  constructor
  · intro h A p q a
    exact h A a (p a) (q a)
  intro h A a P Q
  exact @h A (fun _ => P) (fun _ => Q) a

theorem contactExact :
    (eight ∧ t048.{0} ∧ eliminate ∧ diagonals ∧ anchors ∧ proofRule) ↔
    filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual := by
  refine Iff.trans ?_ diagonalExact
  constructor
  · rintro ⟨h,a,d,v,b,r⟩
    have p := (anchorTest h d v.2.2.1 v.2.2.2 a).mp b
    obtain ⟨z,k,app,neg,nil,one,u,t⟩ := h
    exact ⟨⟨⟨z,p,k,nil,u,a,d⟩,app,neg,one,proofExact.mp r,t⟩,v⟩
  rintro ⟨⟨s,app,neg,one,add,t⟩,v⟩
  have j := samplesOf s
  obtain ⟨z,_,k,nil,u,a,d⟩ := s
  exact ⟨⟨z,k,app,neg,nil,one,u,t⟩,a,d,v,⟨j.1,j.2.1⟩,proofExact.mpr add⟩

/-- The following results test the *additional* commonValue assumption. -/
def bitTable : Prop :=
  ((true=true) ∨ (true=true)) = (true=true) ∧
  ∀ b : Bool, (False → b=true) = (true=true) ∧ ((true=true) → b=true) = (b=true)

def coded (P : Prop) := P = (true=true) ∨ P = False

theorem codedEq (c : commonValue) (z : t001.{0}) (d : eliminate)
    {A : Type} (a b : A) : coded (a=b) := by
  cases splitTruth d (a=b) with
  | inl e => subst b; exact .inl (c a)
  | inr no => exact .inr (falsePair z no)

theorem compareCoded {P Q : Prop} (x : coded P) (y : coded Q) (i : P ↔ Q) : P = Q := by
  cases x with
  | inl p =>
    cases y with
    | inl q => exact p.trans q.symm
    | inr q => exact (Eq.mp q (i.mp (Eq.mpr p rfl))).elim
  | inr p =>
    cases y with
    | inl q => exact (Eq.mp p (i.mpr (Eq.mpr q rfl))).elim
    | inr q => exact p.trans q.symm

theorem codedArrow (t : bitTable) (z : t001.{0}) {P : Prop} (x : coded P) (b : Bool) :
    coded (P → b=true) := by
  cases x with
  | inl eq =>
    have r := (congrArg (fun R : Prop => R → b=true) eq).trans (t.2 b).2
    cases b with
    | true => exact .inl r
    | false => exact .inr (r.trans (falsePair z (fun k => by cases k)))
  | inr eq => exact .inl ((congrArg (fun R : Prop => R → b=true) eq).trans (t.2 b).1)

/-- A universal built from two-valued tests is itself two-valued. The
    witnesses are two explicit sections, with no choice of Boolean function. -/
theorem codedAll (c : commonValue) (z : t001.{0}) (u : t047.{1,1}) (d : eliminate)
    {A : Type} {P : A → Prop} (h : ∀ a, coded (P a)) : coded (∀ a, P a) := by
  let f := fun (a : A) (_ : PLift (¬P a)) => false
  let g := fun (a : A) (_ : PLift (¬P a)) => true
  have step (a : A) : P a = (f a = g a) := by
    apply compareCoded (h a) (codedEq c z d _ _)
    constructor
    · intro p
      exact ruleExt u (fun n => (n.down p).elim)
    intro eq
    exact d _ (fun n => Bool.noConfusion (show false=true from congrFun eq ⟨n⟩))
  have e : (∀ a, P a) = (f=g) :=
    (congrArg (fun k : A → Prop => ∀ a, k a) (ruleExt u step)).trans (@u A _ f g).symm
  exact Eq.mpr (congrArg coded e) (codedEq c z d f g)

theorem codedMember (c : commonValue) (z : t001.{0}) (d : eliminate)
    (p : t034) (app : t040.{0}) (nil : t045.{0}) (one : t046.{0})
    {A : Type} (a : A) (xs : List A) : coded (a ∈ xs) := by
  have ft := falsePair z (show false ≠ true by intro k; cases k)
  have val {P : Prop} (h : coded P) : ∃ b : Bool, P = (b=true) :=
    h.elim (fun e => ⟨true,e⟩) (fun e => ⟨false,e.trans ft.symm⟩)
  induction xs with
  | nil => exact .inr (@nil A a)
  | cons b xs ih =>
    obtain ⟨x,r⟩ := val (codedEq c z d a b)
    obtain ⟨y,s⟩ := val ih
    let l : Expr := .select (fun _ => x)
    let m : Expr := .select (fun _ => y)
    let ρ : Nat → Nat := fun _ => 0
    have uv : ((x || y) = true) = (x=true ∨ y=true) :=
      (p (.join l m) 0 true ρ).symm.trans (congrArg₂ Or (p l 0 true ρ) (p m 0 true ρ))
    have e := (@cons app one A b xs a).trans ((congrArg₂ Or r s).trans uv.symm)
    exact Eq.mpr (congrArg coded e) (codedEq c z d _ _)

theorem testLists (c : commonValue) (t : bitTable) (z : t001.{0}) (d : eliminate)
    (p : t034) (app : t040.{0}) (nil : t045.{0}) (one : t046.{0}) (u : t047.{1,1}) :
    t048.{0} := by
  intro A f xs
  refine compareCoded (codedEq c z d _ _) (codedAll c z u d
    (fun a => codedArrow t z (codedMember c z d p app nil one a xs) (f a))) ?_
  induction xs with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => rfl⟩
  | cons a xs ih =>
    refine (Iff.of_eq (boolAnd p (f a) (xs.all f))).trans ?_
    constructor
    · rintro ⟨x,y⟩ b h
      cases h with
      | head => exact x
      | tail _ k => exact ih.mp y b k
    · exact fun h => ⟨h _ (.head _),ih.mpr (fun b k => h b (.tail _ k))⟩

theorem tableOf (c : commonValue) (s : six) (one : t046.{0}) : bitTable := by
  let e : Expr := .select (fun _ => true)
  let ρ : Nat → Nat := fun _ => 0
  have u := s.2.1 e 0 true ρ
  refine ⟨(congrArg₂ Or u.symm u.symm).trans (s.2.1 (.join e e) 0 true ρ),?_⟩
  intro b
  refine ⟨(samplesOf s).2.2 b,?_⟩
  have e : (∀ x ∈ [()], b=true) = (∀ _ : Unit, (true=true) → b=true) := by
    apply points s
    intro x
    cases x
    exact congrArg (fun P : Prop => P → b=true) ((@one Unit () ()).trans (c ()))
  have j := (@s.2.2.2.2.2.1 Unit (fun _ => b) [()]).trans (e.trans (@s.2.2.1 _ Unit ⟨()⟩))
  cases b <;> exact j.symm

theorem tablePolarity (c : commonValue) (t : bitTable) (z : t001.{0})
    (app : t040.{0}) (neg : t042) (nil : t045.{0}) (one : t046.{0}) : t034 := by
  have law : zeroLaw := by
    intro A _ _
    exact (c (0:A)).trans (t.1.symm.trans (congrArg₂ Or (c _).symm (c _).symm))
  have ft := falsePair z (show false ≠ true by intro k; cases k)
  have n : (¬(true=true)) = False :=
    (congrArg (fun P : Prop => (true=true) → P) ft.symm).trans ((t.2 false).2.trans ft)
  exact polarityFrom z app neg nil one law n ⟨c 1,c false,fun b => (t.2 b).1⟩

theorem uniformTests (c : commonValue) (h : eight) (d : eliminate) :
    bitTable ↔ t034 ∧ t048.{0} := by
  obtain ⟨z,k,app,neg,nil,one,u,_⟩ := h
  constructor
  · intro t
    have p := tablePolarity c t z app neg nil one
    exact ⟨p,testLists c t z d p app nil one u⟩
  rintro ⟨p,a⟩
  exact tableOf c ⟨z,p,k,nil,u,a,d⟩ one

theorem uniformExact (c : commonValue) :
    (eight ∧ eliminate ∧ proofRule ∧ bitTable) ↔
    filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual := by
  refine Iff.trans ?_ (underCommon c)
  constructor
  · rintro ⟨h,d,r,b⟩
    obtain ⟨p,a⟩ := (uniformTests c h d).mp b
    obtain ⟨z,k,app,neg,nil,one,u,t⟩ := h
    exact ⟨⟨z,p,k,nil,u,a,d⟩,app,neg,one,proofExact.mp r,t⟩
  rintro ⟨s,app,neg,one,add,t⟩
  have b := tableOf c s one
  obtain ⟨z,_,k,nil,u,_,d⟩ := s
  exact ⟨⟨z,k,app,neg,nil,one,u,t⟩,d,proofExact.mpr add,b⟩

/-- The empty-list fragment has an exact criterion without commonValue
    or any rule on nonempty lists. -/
def vacantLists : Prop :=
  ∀ (A : Type) (p : A → Bool), (true=true) = (∀ x ∈ ([] : List A), p x=true)

theorem vacantExact (k : t036.{1}) (nil : t045.{0}) (u : t047.{1,1}) (d : eliminate) :
    vacantLists ↔ (∀ b : Bool, (False → b=true) = (true=true)) ∧ emptySections := by
  have clear (A : Type) (p : A → Bool) :
      (∀ x ∈ ([] : List A), p x=true) = (∀ x : A, False → p x=true) := by
    apply congrArg (fun h : A → Prop => ∀ x, h x)
    apply ruleExt u
    intro x
    exact congrArg (fun P : Prop => P → p x=true) (@nil A x)
  constructor
  · intro a
    have t (b : Bool) : (False → b=true) = (true=true) :=
      ((a Unit (fun _ => b)).trans
        ((clear Unit (fun _ => b)).trans (@k _ Unit ⟨()⟩))).symm
    refine ⟨t,(sectionTest k u d).mpr ?_⟩
    intro A
    exact ((a A (fun _ => true)).trans ((clear A (fun _ => true)).trans
      (congrArg (fun P : Prop => ∀ _ : A, P) (t true)))).symm
  rintro ⟨t,e⟩ A p
  refine ((sectionTest k u d).mp e A).symm.trans (Eq.trans ?_ (clear A p).symm)
  apply congrArg (fun h : A → Prop => ∀ x, h x)
  apply ruleExt u
  intro x
  exact (t (p x)).symm
