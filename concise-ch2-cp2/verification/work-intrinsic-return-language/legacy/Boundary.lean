/-- A single observational test on two constant functions. The domain
    is a lifted proposition. No dependent functions occur in this test. -/
def controls : Prop :=
  ∀ (P : Prop) (B : Type) (x y : B),
    (fun _ : PLift P => x) ≠ (fun _ : PLift P => y) →
      ∃ _ : PLift P, (x=y) = False

theorem controlZero (w : controls) : t001.{0} := by
  intro A zero two n
  have no : (2:A) ≠ 0 := NeZero.ne _
  exact (w True A 2 0 (fun k => no (congrFun k ⟨True.intro⟩))).elim (fun _ h => h)

/-- Point detection for the two constant bits already implies double
    negation elimination, including when the proposition is arbitrary. -/
theorem controlDNE (w : controls) : eliminate := by
  intro P nn
  have no : (fun _ : PLift P => false) ≠ (fun _ : PLift P => true) :=
    fun k => nn (fun p => Bool.noConfusion (congrFun k ⟨p⟩))
  exact (w P Bool false true no).elim (fun a _ => a.down)

theorem controlsOf (z : t001.{0}) (u : t047.{1,1}) (d : eliminate) : controls := by
  intro P B x y no
  have p : P := d _ (fun np => no (ruleExt u (fun a => (np a.down).elim)))
  have diff : x ≠ y := fun e => no (congrArg (fun b => fun _ : PLift P => b) e)
  exact ⟨⟨p⟩,falsePair z diff⟩

/-- Only the positive half of the historical function test. -/
def positiveSections : Prop :=
  ∀ {A : Type} {B : A → Type} (f g : ∀ a, B a),
    (∀ a, f a = g a) → (f=g) = (∀ a, f a = g a)

theorem positiveExt (p : positiveSections) : dependentExt.{0} :=
  fun {_ _ f g} h => Eq.mpr (p f g h) h

/-- One section supplies all the diagonal labels. Nothing here
    chooses a family out of pointwise existential witnesses. -/
def labelled {A : Type} (P : A → Prop) : Prop :=
  ∃ (B : A → Type) (s : ∀ a, B a), ∀ a, P a = diagEq (s a) ∨ P a = False

def mixedLabels : Prop :=
  ∀ (A : Type) (P : A → Prop), labelled P → (∃ a, P a) → (∃ b, P b = False) →
    (∀ a, P a) = False

/-- A decision is an input to this family, never the output of a
    classical decision function. -/
def fibre (B : Type) {P : Prop} : Decidable P → Type
  | .isTrue _ => B
  | .isFalse _ => Bool

def reading {B : Type} {P : Prop} (x : B) (b : Bool) : (i : Decidable P) → fibre B i
  | .isTrue _ => x
  | .isFalse _ => b

theorem readLabel (z : t001.{0}) (k : t036.{1}) (u : t047.{1,1})
    {B : Type} {P : Prop} (x : B) (r : P = diagEq x ∨ P = False) :
    (reading (P:=P) x false = reading (P:=P) x true) = P := by
  have inhabited : Nonempty (Decidable P) := by
    cases r with
    | inl yes => exact ⟨.isTrue (Eq.mpr yes rfl)⟩
    | inr no => exact ⟨.isFalse (fun p => Eq.mp no p)⟩
  refine (@u _ _ _ _).trans (Eq.trans ?_ (@k P (Decidable P) inhabited))
  apply congrArg (fun h : Decidable P → Prop => ∀ a, h a)
  apply ruleExt u
  intro i
  cases i with
  | isTrue h => exact ((r.resolve_right (fun no => Eq.mp no h))).symm
  | isFalse h =>
    have np := r.resolve_left (fun yes => h (Eq.mpr yes rfl))
    exact (falsePair z (show false≠true by intro e; cases e)).trans np.symm

/-- A labelled predicate over any type has a literal representation
    by comparing two sections, even when its labels disagree. -/
theorem labelEquality (z : t001.{0}) (k : t036.{1}) (u : t047.{1,1})
    {A : Type} {P : A → Prop} (v : labelled P) :
    ∃ (B : A → Type) (f g : ∀ a, B a), (∀ a, P a) = (f=g) := by
  obtain ⟨B,s,r⟩ := v
  let f := fun a => reading (P:=P a) (s a) false
  let g := fun a => reading (P:=P a) (s a) true
  refine ⟨_,f,g,Eq.symm ((@u _ _ f g).trans ?_)⟩
  exact congrArg (fun h : A → Prop => ∀ a, h a)
    (ruleExt u (fun a => readLabel z k u (s a) (r a)))

theorem labelFailure (z : t001.{0}) (k : t036.{1}) (u : t047.{1,1})
    {A : Type} {P : A → Prop} (v : labelled P) (no : ¬ ∀ a, P a) :
    (∀ a, P a) = False := by
  obtain ⟨_,_,_,e⟩ := labelEquality z k u v
  exact e.trans (falsePair z (fun h => no (Eq.mpr e h)))

theorem liftSections (k : t036.{1}) (w : controls) (p : positiveSections)
    (m : mixedLabels) : t047.{1,1} := by
  have d := controlDNE w
  have z : t001.{0} := controlZero w
  intro A B f g
  cases splitTruth d (∀ a, f a=g a) with
  | inl yes => exact p f g yes
  | inr no =>
    refine (falsePair z (fun e : f=g => no (congrFun e))).trans (Eq.symm ?_)
    have fail : ∃ b, (f b=g b) = False := by
      refine d _ (fun none => no ?_)
      intro a
      exact d _ (fun diff => none ⟨a,falsePair z diff⟩)
    cases splitTruth d (∃ a, f a=g a) with
    | inl hit =>
      refine m A (fun a => f a=g a) ⟨B,f,?_⟩ hit fail
      intro a
      cases splitTruth d (f a=g a) with
      | inl eq => exact .inl (congrArg (fun b => f a=b) eq.symm)
      | inr diff => exact .inr (falsePair z diff)
    | inr none =>
      obtain ⟨b,_⟩ := fail
      refine Eq.trans ?_ (@k False A ⟨b⟩)
      exact congrArg (fun h : A → Prop => ∀ a, h a)
        (positiveExt p (fun a => falsePair z (fun e => none ⟨a,e⟩)))

theorem sectionExact (k : t036.{1}) :
    (t001.{0} ∧ t047.{1,1} ∧ eliminate) ↔
    (controls ∧ positiveSections ∧ mixedLabels) := by
  constructor
  · rintro ⟨z,u,d⟩
    refine ⟨controlsOf z u d,fun f g _ => @u _ _ f g,?_⟩
    rintro A P v _ ⟨a,no⟩
    exact labelFailure z k u v (fun all => Eq.mp no (all a))
  rintro ⟨w,p,m⟩
  exact ⟨controlZero w,liftSections k w p m,controlDNE w⟩

/-- Any single literal self-comparison on any small type is allowed. -/
def representable (P : Prop) := (∃ (B : Type) (x : B), P = diagEq x) ∨ P = False

def branchType (B C : Type) {P : Prop} : Decidable P → Type
  | .isTrue _ => B
  | .isFalse _ => C

def branch {B C : Type} (x : B) (y : C) (P : Prop) :
    (d : Decidable P) → branchType B C d
  | .isTrue _ => x
  | .isFalse _ => y

theorem branchLeft (k : t036.{1}) (u : t047.{1,1}) {B C : Type} {P : Prop}
    (x : B) (y : C) (p : P) : diagEq (branch x y P) = diagEq x := by
  refine (@u _ _ (branch x y P) (branch x y P)).trans
    (Eq.trans ?_ (@k (diagEq x) (Decidable P) ⟨.isTrue p⟩))
  apply congrArg (fun h : Decidable P → Prop => ∀ d, h d)
  apply ruleExt u
  intro i
  cases i with
  | isTrue _ => rfl
  | isFalse no => exact (no p).elim

theorem branchRight (k : t036.{1}) (u : t047.{1,1}) {B C : Type} {P : Prop}
    (x : B) (y : C) (no : ¬P) : diagEq (branch x y P) = diagEq y := by
  refine (@u _ _ (branch x y P) (branch x y P)).trans
    (Eq.trans ?_ (@k (diagEq y) (Decidable P) ⟨.isFalse no⟩))
  apply congrArg (fun h : Decidable P → Prop => ∀ d, h d)
  apply ruleExt u
  intro i
  cases i with
  | isTrue p => exact (no p).elim
  | isFalse _ => rfl

/-- Finite support lets separately given witnesses be combined without
    a global decision function and without a choice principle. -/
theorem finiteSection (k : t036.{1}) (u : t047.{1,1}) (d : eliminate)
    {A : Type} (P : A → Prop) (xs : List A) (h : ∀ a ∈ xs, representable (P a)) :
    ∃ (B : A → Type) (s : ∀ a, B a), ∀ a,
      (a ∈ xs → P a = diagEq (s a) ∨ P a = False) ∧
      (a ∉ xs → diagEq (s a) = (true=true)) := by
  induction xs with
  | nil => exact ⟨fun _ => Bool,fun _ => true,fun _ => ⟨fun m => (nomatch m),fun _ => rfl⟩⟩
  | cons b xs ih =>
    obtain ⟨C,r,hr⟩ := ih fun a m => h a (.tail _ m)
    have hb : ∃ (B : Type) (x : B), P b = diagEq x ∨ P b = False := by
      cases h b (.head _) with
      | inl e =>
        obtain ⟨B,x,yes⟩ := e
        exact ⟨B,x,.inl yes⟩
      | inr no => exact ⟨Bool,true,.inr no⟩
    obtain ⟨B,x,tag⟩ := hb
    refine ⟨_,fun a => branch x (r a) (a=b),?_⟩
    intro a
    cases splitTruth d (a=b) with
    | inl yes =>
      subst a
      exact ⟨fun _ => tag.imp_left (fun e => e.trans (branchLeft k u x (r b) rfl).symm),
        fun no => (no (.head _)).elim⟩
    | inr no =>
      have e := branchRight k u x (r a) no
      constructor
      · intro mem
        have hit : a ∈ xs := by
          cases mem with
          | head => exact (no rfl).elim
          | tail _ m => exact m
        exact ((hr a).1 hit).imp_left (fun yes => yes.trans e.symm)
      exact fun out => e.trans ((hr a).2 (fun m => out (.tail _ m)))

theorem finiteFailure (z : t001.{0}) (k : t036.{1}) (u : t047.{1,1}) (d : eliminate)
    {A : Type} (P : A → Prop) (xs : List A) (h : ∀ a ∈ xs, representable (P a))
    (other : ∀ a, a ∉ xs → P a = (true=true)) (no : ¬ ∀ a, P a) :
    (∀ a, P a) = False := by
  obtain ⟨B,r,v⟩ := finiteSection k u d P xs h
  refine labelFailure z k u ⟨B,r,?_⟩ no
  intro a
  cases splitTruth d (a ∈ xs) with
  | inl hit => exact (v a).1 hit
  | inr miss => exact .inl ((other a miss).trans ((v a).2 miss).symm)

/-- A failure outside the finite diagonal fragment. -/
def outsideLabels {A : Type} (xs : List A) (f : A → Bool) :=
  ∃ a, a ∈ xs ∧ ¬ representable (a ∈ xs → f a=true)

def languageRows : Prop :=
  ∀ (A : Type) (xs : List A), thin xs →
    (relevant xs (fun _ => true) → irregular xs (fun _ => true) →
      (∀ x ∈ xs, true=true) = (true=true)) ∧
    ∀ f : A → Bool, relevant xs f → outsideLabels xs f → (∃ a, a ∈ xs ∧ f a=false) →
      (∀ x ∈ xs, f x=true) = False

theorem outsideIrregular {A : Type} {xs : List A} {f : A → Bool}
    (bad : outsideLabels xs f) : irregular xs f := by
  obtain ⟨a,hit,no⟩ := bad
  refine ⟨a,hit,fun h => no ?_⟩
  exact h.imp_left (fun e => ⟨Bool,true,e⟩)

theorem languageExactRows (h : eight) (d : eliminate) (t : bitTable) :
    focusedRows ↔ languageRows := by
  constructor
  · intro test A xs n
    exact ⟨(test A xs n).1,fun f r bad => (test A xs n).2 f r (outsideIrregular bad)⟩
  intro test A xs n
  refine ⟨(test A xs n).1,?_⟩
  intro f rel _ fail
  cases splitTruth d (outsideLabels xs f) with
  | inl bad => exact (test A xs n).2 f rel bad fail
  | inr ok =>
    refine finiteFailure h.1 h.2.1 h.2.2.2.2.2.2.1 d (fun a => a ∈ xs → f a=true) xs ?_ ?_ ?_
    · exact fun a ha => d _ (fun bad => ok ⟨a,ha,bad⟩)
    · intro a no
      exact (congrArg (fun p : Prop => p → f a=true) (memberAbsent h no)).trans (t.2 (f a)).1
    obtain ⟨a,ha,no⟩ := fail
    exact fun all => Bool.noConfusion (no.symm.trans (all a ha))

def five : Prop :=
  t036.{1} ∧ t042 ∧ t045.{0} ∧ t049.{0} ∧ t054

def language : Prop :=
  controls ∧ positiveSections ∧ mixedLabels ∧
  anchors ∧ proofRule ∧ emptySections ∧ languageRows ∧ arrows ∧
  neutral ∧ longRuns ∧ (∀ x : Expr, diagEq x = (true=true)) ∧
  (∀ a : Atom, absorbs (diagEq a)) ∧
  (∀ {k : Kind} (t : Construction k), diagEq t = leafTest t) ∧ nilLaw ∧ zeroLaw ∧ natLaw

theorem languageExact :
    (five ∧ language) ↔ filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual := by
  refine Iff.trans ?_ focusExact
  constructor
  · rintro ⟨⟨k,g,nil,step,assoc⟩,w,p,m,a,r,em,rows,ar,nt,l,e,t,test,v,z,n⟩
    obtain ⟨q,u,d⟩ := (sectionExact k).mpr ⟨w,p,m⟩
    have run := (runsExact d nil step).mpr ⟨nt,l⟩
    obtain ⟨app,one⟩ := (appendExact q d nil).mpr ⟨step,run⟩
    have bit := (bitsExact q a n z).mpr ar
    have h : eight := ⟨q,k,app,g,nil,one,u,assoc⟩
    exact ⟨⟨q,k,g,nil,u,step,assoc⟩,d,a,r,em,(languageExactRows h d bit).mpr rows,
      ar,nt,l,e,t,test,v,z,n⟩
  rintro ⟨⟨q,k,g,nil,u,step,assoc⟩,d,a,r,em,rows,ar,nt,l,e,t,test,v,z,n⟩
  obtain ⟨w,p,m⟩ := (sectionExact k).mp ⟨q,u,d⟩
  have run := (runsExact d nil step).mpr ⟨nt,l⟩
  obtain ⟨app,one⟩ := (appendExact q d nil).mpr ⟨step,run⟩
  have bit := (bitsExact q a n z).mpr ar
  have h : eight := ⟨q,k,app,g,nil,one,u,assoc⟩
  exact ⟨⟨k,g,nil,step,assoc⟩,w,p,m,a,r,em,(languageExactRows h d bit).mp rows,
    ar,nt,l,e,t,test,v,z,n⟩

theorem equalityLabel (z : t001.{0}) (d : eliminate) {P : Prop} :
    representable P ↔ ∃ (B : Type) (x y : B), P = (x=y) := by
  constructor
  · intro h
    cases h with
    | inl yes =>
      obtain ⟨B,x,e⟩ := yes
      exact ⟨B,x,x,e⟩
    | inr no =>
      exact ⟨Bool,false,true,no.trans
        (falsePair z (show false≠true by intro q; cases q)).symm⟩
  rintro ⟨B,x,y,e⟩
  cases splitTruth d (x=y) with
  | inl same => exact .inl ⟨B,x,e.trans (congrArg (fun v => x=v) same.symm)⟩
  | inr no => exact .inr (e.trans (falsePair z no))

/-- A universally quantified row of equalities, trivial off a finite list,
    itself has a literal equality representation. -/
theorem finiteEquality (z : t001.{0}) (k : t036.{1}) (u : t047.{1,1}) (d : eliminate)
    {A : Type} (P : A → Prop) (xs : List A)
    (h : ∀ a ∈ xs, ∃ (B : Type) (x y : B), P a = (x=y))
    (other : ∀ a, a ∉ xs → P a = (true=true)) :
    ∃ (B : Type) (x y : B), (∀ a, P a) = (x=y) := by
  obtain ⟨B,r,v⟩ := finiteSection k u d P xs (fun a ha => (equalityLabel z d).mpr (h a ha))
  have lab : labelled P := by
    refine ⟨B,r,?_⟩
    intro a
    cases splitTruth d (a ∈ xs) with
    | inl hit => exact (v a).1 hit
    | inr miss => exact .inl ((other a miss).trans ((v a).2 miss).symm)
  obtain ⟨_,f,g,e⟩ := labelEquality z k u lab
  exact ⟨_,f,g,e⟩
