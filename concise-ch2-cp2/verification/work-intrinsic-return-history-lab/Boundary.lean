/-- Two additional universe instances already in the original schemes.
Only the empty list instance of test 48 is needed. -/
def nilAll : Prop :=
  ∀ (A : Type) (f : A → Bool), (true=true) = (∀ x : A, x ∈ ([] : List A) → f x=true)

def finiteInputs : Prop :=
  t036.{0} ∧ t036.{1} ∧ t050.{1} ∧ nilAll

def finiteLaws : Prop :=
  r1 ∧ t048.{0} ∧ t050.{0} ∧ t042 ∧ t054 ∧ arrows ∧ natEnds ∧
  ∀ P Q : Prop, (P ∧ Q) = (Q ∧ P)

theorem deriveFinite (e : dependentExt.{0}) (d : eliminate)
    (h : finiteInputs) : finiteLaws := by
  obtain ⟨b,k,i,n⟩ := h
  have x : ∀ {A : Type} {f g : A → Prop}, (∀ a, f a=g a) → f=g :=
    fun {_ _ _} p => e p
  have c := splitTruth d
  refine ⟨?_,?_,?_,?_,?_,FiniteRules.arrows b k x i n,?_,FiniteRules.exchange b k x i⟩
  · intro m p
    exact FiniteRules.finite b k x i c n
  · intro A p xs
    exact FiniteRules.listAll b k x i c n
  · intro A p q a
    exact FiniteRules.proofInsert b k i
  · intro P Q
    exact FiniteRules.negative b k x i c
  · intro P Q R
    exact FiniteRules.associate b k x i c n
  intro j
  exact ⟨@b False (j=j) ⟨rfl⟩,FiniteRules.leftUnit b k x i n (diagEq j)⟩

theorem noOutside (b : t036.{0}) (z : t001.{0}) : languageRows := by
  intro A xs _
  constructor
  · rintro _ ⟨a,m,no⟩
    exact (no (.inl (@b _ _ ⟨m⟩))).elim
  rintro f _ ⟨a,m,no⟩ _
  apply False.elim
  apply no
  cases f a with
  | true => exact .inl ⟨Bool,true,@b _ _ ⟨m⟩⟩
  | false =>
    exact .inr ((@b _ _ ⟨m⟩).trans (falsePair z (fun eq => Bool.noConfusion eq)))

def finiteRemainder : Prop :=
  finiteInputs ∧ t045.{0} ∧ t049.{0} ∧ t001.{0} ∧ mapDiagonals ∧ mixedLabels ∧
  anchors ∧ neutral ∧ longRuns ∧ (∀ x : Expr, diagEq x = (true=true)) ∧
  (∀ {k : Kind} (t : Construction k), diagEq t = leafTest t) ∧ zeroLaw

theorem finiteCalibration {X : Type} (K : X → X → X → Prop) (e : X) :
    (archive ∧ t036.{0} ∧ t050.{1}) ↔ nameTest.{0} K ∧ finiteRemainder := by
  constructor
  · rintro ⟨h,b,i⟩
    have lst : t048.{0} := (sixOf h.1).2.2.2.2.2.1
    obtain ⟨m,⟨k,_,nil,step,_⟩,z,f,mixed,a,_,_,_,_,nt,l,expr,trees,law,_,_⟩ :=
      (exactCalibration K e).mp h
    exact ⟨m,⟨b,k,i,fun A p => @lst A p []⟩,nil,step,z,f,mixed,a,nt,l,expr,trees,law⟩
  rintro ⟨m,inp,nil,step,z,f,mixed,a,nt,l,expr,trees,law⟩
  have b : t036.{0} := inp.1
  have k : t036.{1} := inp.2.1
  have t : detects.{0} := nameLower e m
  obtain ⟨d,g⟩ := detectExact.mp t
  have u := (sectionExact k).mpr ⟨constantControls t z,positiveMaps t f,mixed⟩
  obtain ⟨s,lst,r,neg,assoc,ar,n,_⟩ := deriveFinite g d inp
  have empty : emptySections := by
    intro A no
    let h := fun _ : A => true
    refine (@u.2.1 A (fun _ => Bool) h h).trans ?_
    refine Eq.trans ?_ (@lst A h []).symm
    apply congrArg (fun q : A → Prop => ∀ x, q x)
    apply g
    intro x
    exact (no x).elim
  exact ⟨(exactCalibration K e).mpr
    ⟨m,⟨k,neg,nil,step,assoc⟩,z,f,mixed,a,proofExact.mpr r,empty,noOutside b z,
      ar,nt,l,expr,trees,law,n,(splitExact z k u.2.1 d).mp s⟩,b,inp.2.2.1⟩

