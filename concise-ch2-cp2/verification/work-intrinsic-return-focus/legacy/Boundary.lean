/-- The Boolean disjunction is the zero test at the first natural anchor. -/
theorem trueUnion (a : anchors) (z : zeroLaw) :
    ((true=true) ∨ (true=true)) = (true=true) :=
  (congrArg₂ Or a.1.symm a.1.symm).trans ((natOr z 1).symm.trans a.1)

theorem trueFalse (k : t001.{0}) (a : anchors) (n : natLaw) :
    ((true=true) → false=true) = (false=true) := by
  have e := falsePair k (show false≠true by intro h; cases h)
  exact (congrArg₂ (fun p q : Prop => p → q) a.1.symm e).trans ((n 1).1.trans e.symm)

def arrows : Prop :=
  (¬ False)=(true=true) ∧ (False→true=true)=(true=true) ∧ ((true=true)→true=true)=(true=true)

theorem bitsExact (k : t001.{0}) (a : anchors) (n : natLaw) (z : zeroLaw) :
    bitTable ↔ arrows := by
  have e := falsePair k (show false≠true by intro h; cases h)
  constructor
  · intro t
    exact ⟨(congrArg (fun p : Prop => False→p) e.symm).trans (t.2 false).1,t.2 true⟩
  rintro ⟨f,t⟩
  refine ⟨trueUnion a z,?_⟩
  intro b
  cases b
  · exact ⟨(congrArg (fun p : Prop => False→p) e).trans f,trueFalse k a n⟩
  exact t

/-- Only equality *with a single letter* needs to be decidable here. -/
theorem decideOr (law : zeroLaw) {A : Type} (j : A)
    [DecidablePred (fun a => a=j)] : diagEq j = (diagEq j ∨ diagEq j) := by
  let m : MulZeroClass A := {
    mul := fun a b => if a = j then j else b
    zero := j
    zero_mul := fun _ => if_pos rfl
    mul_zero := fun a => by
      by_cases h : a=j
      · exact if_pos h
      exact if_neg h }
  have nz : @NoZeroDivisors A m.toMul m.toZero := by
    refine @NoZeroDivisors.mk A m.toMul m.toZero ?_
    intro a b k
    change (if a=j then j else b) = j at k
    by_cases h : a=j
    · exact .inl h
    exact .inr ((if_neg h).symm.trans k)
  exact @law A m nz

def neutral : Prop :=
  (False ∨ False) = False ∧ ∀ {A : Type} (a : A),
    (False ∨ diagEq a) = diagEq a ∧ (diagEq a ∨ False) = diagEq a

theorem runsNeutral (nil : t045.{0}) (step : t049.{0}) (run : runs) : neutral := by
  constructor
  · have e := @nil Bool true
    exact (congrArg (fun P => False ∨ P) e.symm).trans
      ((copiesLeft nil run (emptyCopies true)).trans e)
  intro A a
  have e := (run A a).1
  exact ⟨(congrArg (fun P => False ∨ P) e.symm).trans
    ((copiesLeft nil run (moreCopies (emptyCopies a))).trans e),
    (congrArg (fun P => diagEq a ∨ P) (@nil A a).symm).trans
      ((@step A a [] a).symm.trans e)⟩

/-- The new long test is needed only at a failure of disjunction
    idempotence. It never arises at a decidable letter. -/
def exception {A : Type} (a : A) := diagEq a ≠ (diagEq a ∨ diagEq a)

theorem undecided (law : zeroLaw) {A : Type} {a : A} (bad : exception a) :
    ¬ Nonempty (DecidablePred (fun b => b=a)) := by
  rintro ⟨test⟩
  exact bad (@decideOr law A a test)

def longRuns : Prop :=
  ∀ (A : Type) (a : A), exception a → ∀ l r : List A, copies a l → copies a r →
    (a ∈ l ++ r) = (a ∈ l ∨ a ∈ r)

/-- In the idempotent case tails of all positive lengths have the
    same literal value. There is no equality test on other letters. -/
theorem copiesTag (nil : t045.{0}) (step : t049.{0}) (n : neutral)
    {A : Type} {a : A} (idem : diagEq a = (diagEq a ∨ diagEq a))
    {l : List A} (h : copies a l) : (a ∈ l) = False ∨ (a ∈ l) = diagEq a := by
  induction l with
  | nil => exact .inl (@nil A a)
  | cons b l ih =>
    have e := h b (.head _)
    subst b
    apply Or.inr
    apply (@step A a l a).trans
    cases ih (fun c hc => h c (.tail _ hc)) with
    | inl no => exact (congrArg (fun P => diagEq a ∨ P) no).trans (n.2 a).2
    | inr yes => exact (congrArg (fun P => diagEq a ∨ P) yes).trans idem.symm

theorem copiesAppend (nil : t045.{0}) (step : t049.{0}) (n : neutral)
    {A : Type} {a : A} (idem : diagEq a = (diagEq a ∨ diagEq a))
    {l r : List A} (p : copies a l) (q : copies a r) :
    (a ∈ l ++ r) = (a ∈ l ∨ a ∈ r) := by
  have tag := @copiesTag nil step n A a idem
  have same : copies a (l ++ r) := by
    intro b hb
    exact (splitAppend.mp hb).elim (p b) (q b)
  cases tag p with
  | inl no =>
    refine Eq.trans ?_ (congrArg (fun P => P ∨ a ∈ r) no).symm
    cases l with
    | nil =>
      cases tag q with
      | inl u => exact u.trans (n.1.symm.trans (congrArg (fun P => False ∨ P) u).symm)
      | inr u => exact u.trans ((n.2 a).1.symm.trans (congrArg (fun P => False ∨ P) u).symm)
    | cons b t =>
      have e := p b (.head _)
      subst b
      exact (Eq.mp no (.head _)).elim
  | inr yes =>
    have hit : a ∈ l := Eq.mpr yes rfl
    have label := (tag same).resolve_left fun no => Eq.mp no (splitAppend.mpr (.inl hit))
    refine label.trans (Eq.symm ((congrArg (fun P => P ∨ a ∈ r) yes).trans ?_))
    cases tag q with
    | inl u => exact (congrArg (fun P => diagEq a ∨ P) u).trans (n.2 a).2
    | inr u => exact (congrArg (fun P => diagEq a ∨ P) u).trans idem.symm

theorem runsExact (d : eliminate) (nil : t045.{0}) (step : t049.{0}) :
    runs ↔ neutral ∧ longRuns := by
  constructor
  · intro run
    exact ⟨runsNeutral nil step run,fun A a _ => (run A a).2⟩
  rintro ⟨n,rest⟩ A a
  constructor
  · exact (@step A a [] a).trans
      ((congrArg (fun P => diagEq a ∨ P) (@nil A a)).trans (n.2 a).2)
  intro l r p q
  cases splitTruth d (diagEq a = (diagEq a ∨ diagEq a)) with
  | inl idem => exact copiesAppend nil step n idem p q
  | inr bad => exact rest A a bad l r p q

/-- No repeated letter is needed unless its self-comparison fails
    disjunction idempotence. -/
def thin {A : Type} : List A → Prop
  | [] => True
  | a :: xs => (a ∈ xs → exception a) ∧ thin xs

theorem skipOther (h : eight) {A : Type} {a b : A} (no : a ≠ b) (xs : List A) :
    (a ∈ b :: xs) = (a ∈ xs) := by
  obtain ⟨z,_,app,_,nil,one,_⟩ := h
  have e := (falsePair z no).trans (@nil A a).symm
  exact (@cons app one A b xs a).trans
    ((congrArg (fun P => P ∨ a ∈ xs) e).trans (@app A a [] xs).symm)

theorem hitTag (h : eight) (d : eliminate) {A : Type} {a : A}
    (idem : diagEq a = (diagEq a ∨ diagEq a)) {xs : List A} (hit : a ∈ xs) :
    (a ∈ xs) = diagEq a := by
  have app : t040.{0} := h.2.2.1
  have one : t046.{0} := h.2.2.2.2.2.1
  induction xs with
  | nil => exact nomatch hit
  | cons b xs ih =>
    cases splitTruth d (a=b) with
    | inl same =>
      subst b
      apply (@cons app one A a xs a).trans
      cases splitTruth d (a ∈ xs) with
      | inl yes => exact (congrArg (fun P => diagEq a ∨ P) (ih yes)).trans idem.symm
      | inr no =>
        exact (congrArg (fun P => diagEq a ∨ P) (memberAbsent h no)).trans (rightFalse app h.2.2.2.2.1 one a a)
    | inr no =>
      have e := skipOther h no xs
      exact e.trans (ih (Eq.mp e hit))

theorem prune (h : eight) (d : eliminate) {A : Type} (p : A → Prop) (xs : List A) :
    ∃ ys : List A, thin ys ∧ (∀ a ∈ ys, p a) ∧ ∀ a, p a → (a ∈ ys) = (a ∈ xs) := by
  induction xs with
  | nil => exact ⟨[],True.intro,fun _ w => (nomatch w),fun _ _ => rfl⟩
  | cons a xs ih =>
    obtain ⟨ys,t,ok,labels⟩ := ih
    cases splitTruth d (p a) with
    | inr no =>
      refine ⟨ys,t,ok,fun b pb => (labels b pb).trans (skipOther h ?_ xs).symm⟩
      intro e
      subst b
      exact no pb
    | inl pa =>
      cases splitTruth d (a ∈ ys → exception a) with
      | inl yes =>
        refine ⟨a::ys,⟨yes,t⟩,?_,?_⟩
        · intro b hb
          cases hb with
          | head => exact pa
          | tail _ m => exact ok b m
        intro b pb
        have step (l : List A) (x : A) := @cons h.2.2.1 h.2.2.2.2.2.1 A a l x
        exact (step ys b).trans
          ((congrArg (fun P => b=a ∨ P) (labels b pb)).trans (step xs b).symm)
      | inr must =>
        refine ⟨ys,t,ok,?_⟩
        intro b pb
        cases splitTruth d (b=a) with
        | inr no => exact (labels b pb).trans (skipOther h no xs).symm
        | inl eq =>
          subst b
          have mem : a ∈ ys := d _ fun no => must fun w => (no w).elim
          have idem : diagEq a = (diagEq a ∨ diagEq a) := d _ fun no => must fun _ => no
          exact (hitTag h d idem mem).trans
            (hitTag h d idem (show a ∈ a :: xs from .head _)).symm

def relevant {A : Type} (xs : List A) (f : A → Bool) :=
  ∀ a ∈ xs, (a ∈ xs → f a=true) ≠ (true=true)

theorem focusRow (h : eight) (d : eliminate) (t : bitTable) {A : Type}
    (xs : List A) (f : A → Bool) (bad : irregular xs f) :
    ∃ ys : List A, thin ys ∧ relevant ys f ∧ irregular ys f ∧
      (∀ a ∈ ys, f a=true) = (∀ a ∈ xs, f a=true) ∧
      ∀ a ∈ xs, f a=false → a ∈ ys := by
  let p := fun a => (a ∈ xs → f a=true) ≠ (true=true)
  obtain ⟨ys,n,ok,m⟩ := prune h d p xs
  have arrow (a : A) (pa : p a) : (a ∈ ys → f a=true) = (a ∈ xs → f a=true) :=
    congrArg (fun P : Prop => P → f a=true) (m a pa)
  refine ⟨ys,n,fun a ha eq => ok a ha ((arrow a (ok a ha)).symm.trans eq),?_,?_,?_⟩
  · obtain ⟨a,hit,no⟩ := bad
    have pa : p a := fun e => no (.inl e)
    exact ⟨a,Eq.mpr (m a pa) hit,fun k => no (Eq.mp (congrArg coded (arrow a pa)) k)⟩
  · apply congrArg (fun g : A → Prop => ∀ a, g a)
    apply ruleExt h.2.2.2.2.2.2.1
    intro a
    cases splitTruth d ((a ∈ xs → f a=true) = (true=true)) with
    | inr pa => exact arrow a pa
    | inl eq =>
      have no : a ∉ ys := fun hit => ok a hit eq
      exact (congrArg (fun P : Prop => P → f a=true) (memberAbsent h no)).trans
        ((t.2 (f a)).1.trans eq.symm)
  intro a hit fail
  have pa : p a := by
    intro eq
    have yes : a ∈ xs → f a=true := Eq.mpr eq rfl
    exact Bool.noConfusion (fail.symm.trans (yes hit))
  exact Eq.mpr (m a pa) hit

def focusedRows : Prop :=
  ∀ (A : Type) (xs : List A), thin xs →
    (relevant xs (fun _ => true) → irregular xs (fun _ => true) →
      (∀ x ∈ xs, true=true) = (true=true)) ∧
    ∀ f : A → Bool, relevant xs f → irregular xs f → (∃ a, a ∈ xs ∧ f a=false) →
      (∀ x ∈ xs, f x=true) = False

theorem focusedExact (h : eight) (d : eliminate) (t : bitTable) :
    sparseRows ↔ focusedRows := by
  constructor
  · intro r A xs _
    exact ⟨fun _ => (r A xs).1,fun f _ => (r A xs).2 f⟩
  intro r A xs
  constructor
  · intro bad
    obtain ⟨ys,n,rel,i,e,_⟩ := focusRow h d t xs (fun _ => true) bad
    exact e.symm.trans ((r A ys n).1 rel i)
  rintro f bad ⟨a,ha,fa⟩
  obtain ⟨ys,n,rel,i,e,more⟩ := focusRow h d t xs f bad
  exact e.symm.trans ((r A ys n).2 f rel i ⟨a,more a ha fa,fa⟩)

/-- Every listed success in a reduced test has a noncanonical diagonal. -/
theorem successDefect (h : eight) (d : eliminate) (t : bitTable) {A : Type}
    {xs : List A} {f : A → Bool} (rel : relevant xs f) {a : A}
    (hit : a ∈ xs) (yes : f a=true) : diagEq a ≠ (true=true) := by
  intro tag
  exact rel a hit ((codedArrow t h.1 (localMember h d t tag xs) (f a)).resolve_right
    (fun no => Eq.mp no (fun _ => yes)))

/-- At a natural-number counterexample there is no exceptional implication,
    even for a nonconstant predicate and repeated occurrences. -/
theorem naturalFailure (h : eight) (d : eliminate) (z : zeroLaw) (n : natLaw)
    {xs : List Nat} {f : Nat → Bool} {a : Nat} (hit : a ∈ xs) (no : f a=false) :
    (a ∈ xs → f a=true) = False := by
  have e := (congrArg (fun b => b=true) no).trans
    (falsePair h.1 (show false≠true by intro k; cases k))
  exact (congrArg₂ (fun p q : Prop => p → q) (hitTag h d (natOr z a) hit) e).trans (n a).1

theorem mixedNaturals (h : eight) (d : eliminate) (t : bitTable) (z : zeroLaw)
    (n : natLaw) {xs : List Nat} {f : Nat → Bool} (rel : relevant xs f)
    (bad : irregular xs f) : ∃ a, a ∈ xs ∧ f a=true ∧ diagEq a ≠ (true=true) := by
  obtain ⟨a,hit,fail⟩ := bad
  cases e : f a with
  | false => exact (fail (.inr (naturalFailure h d z n hit e))).elim
  | true => exact ⟨a,hit,e,successDefect h d t rel hit e⟩

def focused : Prop :=
  eliminate ∧ anchors ∧ proofRule ∧ emptySections ∧ focusedRows ∧ arrows ∧
  neutral ∧ longRuns ∧ (∀ x : Expr, diagEq x = (true=true)) ∧
  (∀ a : Atom, absorbs (diagEq a)) ∧
  (∀ {k : Kind} (t : Construction k), diagEq t = leafTest t) ∧ nilLaw ∧ zeroLaw ∧ natLaw

theorem focusExact :
    (seven ∧ focused) ↔ filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual := by
  refine Iff.trans ?_ sevenExact
  constructor
  · rintro ⟨⟨k,c,g,nil,u,step,assoc⟩,d,a,r,em,rows,ar,m,l,e,t,test,v,z,n⟩
    have run := (runsExact d nil step).mpr ⟨m,l⟩
    obtain ⟨app,one⟩ := (appendExact k d nil).mpr ⟨step,run⟩
    have bit := (bitsExact k a n z).mpr ar
    have h : eight := ⟨k,c,app,g,nil,one,u,assoc⟩
    exact ⟨⟨k,c,g,nil,u,step,assoc⟩,d,a,r,em,(focusedExact h d bit).mpr rows,bit,run,
      e,t,test,v,z,n⟩
  rintro ⟨⟨k,c,g,nil,u,step,assoc⟩,d,a,r,em,rows,bit,run,e,t,test,v,z,n⟩
  obtain ⟨m,l⟩ := (runsExact d nil step).mp run
  obtain ⟨app,one⟩ := (appendExact k d nil).mpr ⟨step,run⟩
  have h : eight := ⟨k,c,app,g,nil,one,u,assoc⟩
  exact ⟨⟨k,c,g,nil,u,step,assoc⟩,d,a,r,em,(focusedExact h d bit).mp rows,
    (bitsExact k a n z).mp bit,m,l,e,t,test,v,z,n⟩
