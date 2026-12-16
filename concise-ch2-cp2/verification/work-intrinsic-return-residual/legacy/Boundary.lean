/-- Empty lists suffice for universal closure when every comparison
    has one of the two ordinary literal values. -/
theorem rowClosure (z : t001.{0}) (k : t036.{1}) (u : t047.{1,1})
    (d : eliminate) (empty : emptySections) {A : Type}
    {P : A → Prop} (h : ∀ a, coded (P a)) : coded (∀ a, P a) := by
  have top := (sectionTest k u d).mp empty
  have lift (Q : Prop) (c : coded Q) : Q = (∀ _ : PLift (¬Q), False) := by
    cases c with
    | inl yes =>
      refine yes.trans ((top (PLift (¬Q))).symm.trans ?_)
      apply congrArg (fun f : PLift (¬Q) → Prop => ∀ a, f a)
      apply ruleExt u
      intro a
      exact (a.down (Eq.mpr yes rfl)).elim
    | inr no =>
      exact no.trans (@k False (PLift (¬Q)) ⟨⟨fun q => Eq.mp no q⟩⟩).symm
  cases splitTruth d (∀ a, P a) with
  | inl yes =>
    apply Or.inl
    refine Eq.trans ?_ (top A)
    apply congrArg (fun f : A → Prop => ∀ a, f a)
    apply ruleExt u
    intro a
    exact (h a).resolve_right fun no => Eq.mp no (yes a)
  | inr no =>
    let f := fun (a : A) (_ : PLift (¬P a)) => false
    let g := fun (a : A) (_ : PLift (¬P a)) => true
    have eq : (∀ a, P a) = (f=g) := by
      refine Eq.trans ?_ (@u A _ f g).symm
      apply congrArg (fun t : A → Prop => ∀ a, t a)
      apply ruleExt u
      intro a
      refine (lift _ (h a)).trans (Eq.trans ?_ (@u _ _ (f a) (g a)).symm)
      exact congrArg (fun R : Prop => ∀ _ : PLift (¬P a), R)
        (falsePair z (show false ≠ true by intro t; cases t)).symm
    exact .inr (eq.trans (falsePair z (fun e => no (Eq.mpr eq e))))

/-- The function type over an empty domain is a subsingleton with
    a provably canonical self-comparison. Use it as a one-point test. -/
theorem rowTable (s : six) (one : t046.{0}) : bitTable := by
  have p := s.2.1
  let e : Expr := .select (fun _ => true)
  let ρ : Nat → Nat := fun _ => 0
  have r := p e 0 true ρ
  refine ⟨(congrArg₂ Or r.symm r.symm).trans (p (.join e e) 0 true ρ),?_⟩
  let A := Empty → Bool
  let a : A := fun _ => true
  have all : t048.{0} := s.2.2.2.2.2.1
  intro b
  refine ⟨(samplesOf s).2.2 b,?_⟩
  have eq : (∀ x ∈ [a], b=true) = (∀ _ : A, (true=true) → b=true) := by
    apply points s
    intro x
    have xa : x=a := ruleExt s.2.2.2.2.1 (fun w => nomatch w)
    subst x
    exact congrArg (fun Q : Prop => Q → b=true)
      ((@one A a a).trans (emptySectionsOf s Empty (fun w => nomatch w)))
  have r := (@all A (fun _ => b) [a]).trans (eq.trans (@s.2.2.1 _ A ⟨a⟩))
  cases b <;> exact r.symm

def irregular {A : Type} (xs : List A) (f : A → Bool) :=
  ∃ a, a ∈ xs ∧ ¬ coded (a ∈ xs → f a=true)

def sparseRows : Prop :=
  ∀ (A : Type) (xs : List A),
    (irregular xs (fun _ => true) → (∀ x ∈ xs, true=true) = (true=true)) ∧
    ∀ f : A → Bool, irregular xs f → (∃ a, a ∈ xs ∧ f a=false) →
      (∀ x ∈ xs, f x=true) = False

theorem memberAbsent (h : eight) {A : Type} {a : A} {xs : List A}
    (no : a ∉ xs) : (a ∈ xs) = False := by
  obtain ⟨z,_,app,_,nil,one,_⟩ := h
  induction xs with
  | nil => exact @nil _ a
  | cons b xs ih =>
    have n : a ≠ b := by
      intro eq
      subst b
      exact no (.head _)
    have e := ih fun k => no (.tail _ k)
    exact (@cons app one A b xs a).trans
      ((congrArg (fun P => a=b ∨ P) e).trans
        ((rightFalse app nil one a b).trans (falsePair z n)))

theorem ordinaryRows (h : eight) (d : eliminate) (empty : emptySections)
    (t : bitTable) {A : Type} {xs : List A} {f : A → Bool}
    (ok : ¬ irregular xs f) : coded (∀ a ∈ xs, f a=true) := by
  apply rowClosure h.1 h.2.1 h.2.2.2.2.2.2.1 d empty
  intro a
  cases splitTruth d (a ∈ xs) with
  | inl hit => exact d _ (fun no => ok ⟨a,hit,no⟩)
  | inr no =>
    exact .inl ((congrArg (fun P : Prop => P → f a=true) (memberAbsent h no)).trans
      (t.2 (f a)).1)

theorem truthRow (h : eight) (d : eliminate) (t : bitTable) {A : Type}
    {xs : List A} {f : A → Bool} (all : ∀ a ∈ xs, f a=true) :
    (∀ a ∈ xs, f a=true) = (∀ a ∈ xs, true=true) := by
  apply congrArg (fun g : A → Prop => ∀ x, g x)
  apply ruleExt h.2.2.2.2.2.2.1
  intro a
  cases splitTruth d (a ∈ xs) with
  | inl hit => exact congrArg (fun b : Bool => a ∈ xs → b=true) (all a hit)
  | inr no =>
    have e (b : Bool) : (a ∈ xs → b=true) = (true=true) :=
      (congrArg (fun P : Prop => P → b=true) (memberAbsent h no)).trans (t.2 b).1
    exact (e _).trans (e _).symm

theorem rowMeaning (p : t034) {A : Type} (f : A → Bool) (xs : List A) :
    xs.all f = true ↔ ∀ a ∈ xs, f a=true := by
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

theorem rowsOf (s : six) : sparseRows := by
  have law : t048.{0} := s.2.2.2.2.2.1
  intro A xs
  constructor
  · intro _
    have yes := (rowMeaning s.2.1 (fun _ => true) xs).mpr (fun _ _ => rfl)
    exact (@law A (fun _ => true) xs).symm.trans
      (congrArg (fun x : Bool => x=true) yes)
  rintro f _ ⟨a,ha,fa⟩
  refine (@law A f xs).symm.trans (falsePair s.1 ?_)
  intro eq
  exact Bool.noConfusion (fa.symm.trans ((rowMeaning s.2.1 f xs).mp eq a ha))

theorem rowsAll (h : eight) (d : eliminate) (t : bitTable)
    (empty : emptySections) (rest : sparseRows) (p : t034) : t048.{0} := by
  intro A f xs
  have eq := rowMeaning p f xs
  cases splitTruth d (∀ a ∈ xs, f a=true) with
  | inl yes =>
    have hit := eq.mpr yes
    refine (congrArg (fun b : Bool => b=true) hit).trans (Eq.symm
      ((truthRow h d t yes).trans ?_))
    cases splitTruth d (irregular xs (fun _ => true)) with
    | inl bad => exact (rest A xs).1 bad
    | inr ok =>
      exact (ordinaryRows h d empty t ok).resolve_right fun no =>
        Eq.mp no (fun _ _ => rfl)
  | inr no =>
    refine (falsePair h.1 (fun v => no (eq.mp v))).trans (Eq.symm ?_)
    cases splitTruth d (irregular xs f) with
    | inl bad =>
      apply (rest A xs).2 f bad
      apply d
      intro k
      apply no
      intro a ha
      cases u : f a with
      | false => exact (k ⟨a,ha,u⟩).elim
      | true => rfl
    | inr ok =>
      exact (ordinaryRows h d empty t ok).resolve_left fun q => no (Eq.mpr q rfl)

/-- A single canonical member suffices to normalize its entire
    membership formula, irrespective of all other entries. -/
theorem localMember (h : eight) (d : eliminate) (t : bitTable)
    {A : Type} {a : A} (tag : diagEq a = (true=true)) (xs : List A) :
    coded (a ∈ xs) := by
  obtain ⟨z,_,app,_,nil,one,_⟩ := h
  have ft := falsePair z (show false ≠ true by intro eq; cases eq)
  have left := leftFalse app nil one true true
  have right := rightFalse app nil one true true
  have both := (congrArg (fun P => False ∨ P) ft.symm).trans
    ((leftFalse app nil one false true).trans ft)
  induction xs with
  | nil => exact .inr (@nil A a)
  | cons b xs ih =>
    have r := @cons app one A b xs a
    cases splitTruth d (a=b) with
    | inl ab =>
      subst b
      cases ih with
      | inl yes => exact .inl (r.trans ((congrArg₂ Or tag yes).trans t.1))
      | inr no => exact .inl (r.trans ((congrArg₂ Or tag no).trans right))
    | inr diff =>
      cases ih with
      | inl yes => exact .inl (r.trans ((congrArg₂ Or (falsePair z diff) yes).trans left))
      | inr no => exact .inr (r.trans ((congrArg₂ Or (falsePair z diff) no).trans both))

theorem irregularWitness (h : eight) (d : eliminate) (t : bitTable)
    {A : Type} {xs : List A} {f : A → Bool} (bad : irregular xs f) :
    ∃ a, a ∈ xs ∧ diagEq a ≠ (true=true) := by
  obtain ⟨a,hit,no⟩ := bad
  exact ⟨a,hit,fun tag => no (codedArrow t h.1 (localMember h d t tag xs) (f a))⟩

/-- Canonical comparisons are closed under all small dependent
    functions, including those over an empty type. -/
theorem mapLabel (k : t036.{1}) (u : t047.{1,1})
    (d : eliminate) (empty : emptySections) {A : Type} {B : A → Type} (f : ∀ a, B a)
    (h : ∀ a, diagEq (f a) = (true=true)) : diagEq f = (true=true) := by
  refine (@u A B f f).trans (Eq.trans ?_ ((sectionTest k u d).mp empty A))
  exact congrArg (fun g : A → Prop => ∀ a, g a) (ruleExt u h)

theorem exprLabel (s : six) (tests : nodes Expr.select Expr.join Expr.meet) :
    ∀ x : Expr, diagEq x = (true=true) := by
  intro x
  have bits (b : Bool) : diagEq b = (true=true) := by
    cases b
    · exact falseBit s
    rfl
  have together := (boolAnd s.2.1 true true).symm
  induction x with
  | select m =>
      exact (tests.1 m).trans
        (mapLabel s.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.2 (emptySectionsOf s) m (fun i => bits _))
  | join a b u v => exact (tests.2.1 a b).trans ((congrArg₂ And u v).trans together)
  | meet a b u v => exact (tests.2.2.1 a b).trans ((congrArg₂ And u v).trans together)

theorem exprTests (s : six) :
    nodes Expr.select Expr.join Expr.meet ↔ ∀ x : Expr, diagEq x = (true=true) := by
  refine ⟨exprLabel s,?_⟩
  intro val
  have bits (b : Bool) : diagEq b = (true=true) := by
    cases b
    · exact falseBit s
    rfl
  have combine (a b z : Expr) : diagEq z = (diagEq a ∧ diagEq b) :=
    (val z).trans ((boolAnd s.2.1 true true).trans
      (congrArg₂ And (val a).symm (val b).symm))
  have absorb (a : Expr) : absorbs (diagEq a) :=
    ⟨(congrArg₂ And (val a) (zeroTest s).symm).trans
      ((boolAnd s.2.1 true false).symm.trans (zeroTest s)),
      (congrArg₂ And (zeroTest s).symm (val a)).trans
      ((boolAnd s.2.1 false true).symm.trans (zeroTest s))⟩
  refine ⟨?_,fun a b => combine a b _,fun a b => combine a b _,absorb,absorb⟩
  intro m
  exact (val _).trans (mapLabel s.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.2
    (emptySectionsOf s) m (fun i => bits _)).symm

/-- The remaining assertions refer to non-Boolean sectors.
    In particular, no equation 48 or uniform self-equality is assumed. -/
def outside : Prop :=
  emptySections ∧ sparseRows ∧ bitTable ∧ (∀ x : Expr, diagEq x = (true=true)) ∧
  nodes Construction.atom Construction.join Construction.meet ∧ nilLaw ∧ zeroLaw ∧ natLaw

theorem residualExact :
    (eight ∧ eliminate ∧ anchors ∧ proofRule ∧ outside) ↔
    filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual := by
  refine Iff.trans ?_ contactExact
  constructor
  · rintro ⟨h,d,b,r,empty,rows,t,expr,c,n,z,q⟩
    obtain ⟨law,k,app,neg,nil,one,u,_⟩ := id h
    have p := polarityFrom law app neg nil one z
      ((congrArg Not b.1.symm).trans (q 1).1) ⟨b.1,b.2,fun x => (t.2 x).1⟩
    have a : t048.{0} := rowsAll h d t empty rows p
    have s : six := ⟨law,p,k,nil,u,a,d⟩
    exact ⟨h,a,d,⟨⟨(exprTests s).mpr expr,c⟩,n,z,q⟩,b,r⟩
  rintro ⟨h,a,d,⟨⟨expr,c⟩,n,z,q⟩,b,r⟩
  obtain ⟨law,k,_,_,nil,one,u,_⟩ := id h
  have s : six := ⟨law,(anchorTest h d z q a).mp b,k,nil,u,a,d⟩
  exact ⟨h,d,b,r,emptySectionsOf s,rowsOf s,rowTable s one,(exprTests s).mp expr,c,n,z,q⟩

/-- Each query sees a word over a single letter. -/
def copies {A : Type} (a : A) (l : List A) := ∀ b ∈ l, b=a

def runs : Prop :=
  ∀ (A : Type) (a : A), (a ∈ [a]) = diagEq a ∧
    ∀ l r : List A, copies a l → copies a r →
      (a ∈ l ++ r) = (a ∈ l ∨ a ∈ r)

theorem emptyCopies {A : Type} (a : A) : copies a [] :=
  fun _ h => nomatch h

theorem moreCopies {A : Type} {a : A} {l : List A} (c : copies a l) :
    copies a (a :: l) := by
  intro b h
  cases h with
  | head => rfl
  | tail _ k => exact c b k

theorem copiesLeft (nil : t045.{0}) (run : runs)
    {A : Type} {a : A} {l : List A} (c : copies a l) :
    (False ∨ a ∈ l) = (a ∈ l) :=
  (congrArg (fun P => P ∨ a ∈ l) (@nil A a).symm).trans
    ((run A a).2 [] l (emptyCopies a) c).symm

/-- Compress a word and one arbitrary tail together. The tail is
    represented only by a word made of copies of the queried letter. -/
theorem compress (z : t001.{0}) (d : eliminate) (nil : t045.{0})
    (step : t049.{0}) (run : runs) {A : Type} (a : A) (l : List A) :
    ∃ p, copies a p ∧ ∀ r q : List A, copies a q → (a ∈ r) = (a ∈ q) →
      (a ∈ l ++ r) = (a ∈ p ++ q) := by
  induction l with
  | nil => exact ⟨[],emptyCopies a,fun _ _ _ e => e⟩
  | cons b l ih =>
    obtain ⟨p,c,h⟩ := ih
    cases splitTruth d (a=b) with
    | inl hit =>
      subst b
      refine ⟨a :: p,moreCopies c,?_⟩
      intro r q cq e
      exact (@step A a (l ++ r) a).trans
        ((congrArg (fun P => a=a ∨ P) (h r q cq e)).trans (@step A a (p ++ q) a).symm)
    | inr no =>
      refine ⟨p,c,?_⟩
      intro r q cq e
      have pq : copies a (p ++ q) := by
        intro x hx
        exact (splitAppend.mp hx).elim (c x) (cq x)
      exact (@step A b (l ++ r) a).trans
        ((congrArg₂ Or (falsePair z no) (h r q cq e)).trans (copiesLeft nil run pq))

theorem endOfList {A : Type} (xs : List A) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (List.cons a) ih

theorem compressed (z : t001.{0}) (d : eliminate) (nil : t045.{0})
    (step : t049.{0}) (run : runs) {A : Type} (a : A) (l : List A) :
    ∃ p, copies a p ∧ (a ∈ l) = (a ∈ p) := by
  obtain ⟨p,c,h⟩ := compress z d nil step run a l
  have e := h [] [] (emptyCopies a) rfl
  rw [endOfList,endOfList] at e
  exact ⟨p,c,e⟩

theorem appendExact (z : t001.{0}) (d : eliminate) (nil : t045.{0}) :
    (t040.{0} ∧ t046.{0}) ↔ (t049.{0} ∧ runs) := by
  constructor
  · rintro ⟨app,single⟩
    exact ⟨cons app single,fun A a => ⟨@single A a a,fun l r _ _ => @app A a l r⟩⟩
  rintro ⟨step,run⟩
  constructor
  · intro A a l r
    obtain ⟨p,c,h⟩ := compress z d nil step run a l
    obtain ⟨q,cq,e⟩ := compressed z d nil step run a r
    have left := h [] [] (emptyCopies a) rfl
    rw [endOfList,endOfList] at left
    exact (h r q cq e).trans (((run A a).2 p q c cq).trans (congrArg₂ Or left e).symm)
  intro A a b
  cases splitTruth d (a=b) with
  | inl eq => subst b; exact (run A a).1
  | inr no =>
    have f := falsePair z no
    exact (@step A b [] a).trans ((congrArg (fun P => P ∨ a ∈ ([] : List A)) f).trans
      ((copiesLeft nil run (emptyCopies a)).trans ((@nil A a).trans f.symm)))

open ProjectiveArithmetic (Kind Atom)

/-- The six initial labels determine the shape of every literal
    diagonal, as a conjunction of the corresponding leaf comparisons. -/
def leafTest {k : Kind} (t : Construction k) : Prop :=
  Construction.rec (motive := fun _ _ => Prop)
    (fun a => diagEq a) (fun _ _ l r => l ∧ r) (fun _ _ l r => l ∧ r) t

theorem absorbBranches (assoc : t054) {P Q : Prop} (p : absorbs P) (q : absorbs Q) :
    absorbs (P ∧ Q) :=
  ⟨(@assoc P Q False).trans ((congrArg (fun U => P ∧ U) q.1).trans p.1),
    (@assoc False P Q).symm.trans ((congrArg (fun U => U ∧ Q) p.2).trans q.2)⟩

theorem leafExact (assoc : t054) :
    nodes Construction.atom Construction.join Construction.meet ↔
      (∀ a : Atom, absorbs (diagEq a)) ∧
      ∀ {k : Kind} (t : Construction k), diagEq t = leafTest t := by
  constructor
  · rintro ⟨leaf,join,meet,ab,_⟩
    constructor
    · intro a
      exact Eq.mp (congrArg absorbs (leaf a)) (ab (.atom a))
    intro k t
    induction t with
    | atom a => exact leaf a
    | join a b x y => exact (join a b).trans (congrArg₂ And x y)
    | meet a b x y => exact (meet a b).trans (congrArg₂ And x y)
  rintro ⟨ab,row⟩
  have free {k : Kind} (t : Construction k) : absorbs (diagEq t) := by
    refine Eq.mpr (congrArg absorbs (row t)) ?_
    induction t with
    | atom a => exact ab a
    | join _ _ x y => exact absorbBranches assoc x y
    | meet _ _ x y => exact absorbBranches assoc x y
  exact ⟨fun a => row (.atom a),
    fun a b => (row (.join a b)).trans (congrArg₂ And (row a).symm (row b).symm),
    fun a b => (row (.meet a b)).trans (congrArg₂ And (row a).symm (row b).symm),
    free,free⟩

def seven : Prop :=
  t001.{0} ∧ t036.{1} ∧ t042 ∧ t045.{0} ∧ t047.{1,1} ∧ t049.{0} ∧ t054

def remaining : Prop :=
  eliminate ∧ anchors ∧ proofRule ∧ emptySections ∧ sparseRows ∧ bitTable ∧ runs ∧
  (∀ x : Expr, diagEq x = (true=true)) ∧
  (∀ a : Atom, absorbs (diagEq a)) ∧
  (∀ {k : Kind} (t : Construction k), diagEq t = leafTest t) ∧ nilLaw ∧ zeroLaw ∧ natLaw

theorem sevenExact :
    (seven ∧ remaining) ↔ filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual := by
  refine Iff.trans ?_ residualExact
  constructor
  · rintro ⟨⟨z,k,neg,nil,u,step,assoc⟩,d,b,r,em,rows,t,run,e,atom,test,n,law,j⟩
    obtain ⟨app,one⟩ := (appendExact z d nil).mpr ⟨step,run⟩
    exact ⟨⟨z,k,app,neg,nil,one,u,assoc⟩,d,b,r,em,rows,t,e,
      (leafExact assoc).mpr ⟨atom,test⟩,n,law,j⟩
  rintro ⟨⟨z,k,app,neg,nil,one,u,assoc⟩,d,b,r,em,rows,t,e,nodes,n,law,j⟩
  obtain ⟨step,run⟩ := (appendExact z d nil).mp ⟨app,one⟩
  obtain ⟨atom,test⟩ := (leafExact assoc).mp nodes
  exact ⟨⟨z,k,neg,nil,u,step,assoc⟩,d,b,r,em,rows,t,run,e,atom,test,n,law,j⟩
