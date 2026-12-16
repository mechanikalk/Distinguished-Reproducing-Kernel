/- Insert after the pinned Boundary.lean in Concise.Front.Filter. -/

theorem mixedTailExact (e : dependentExt.{0}) (d : eliminate) (h : finiteInputs)
    (f : mapDiagonals) : mixedLabels ↔ MixedRows.tailTest := by
  obtain ⟨b,k,i,n⟩ := h
  have x : ∀ {A : Type} {p q : A → Prop}, (∀ a, p a=q a) → p=q :=
    fun {_ _ _} w => e w
  constructor
  · intro m
    apply MixedRows.restrictTest b x
    intro A B s p lab yes no
    exact m A p ⟨B,s,lab⟩ yes no
  rintro test A p ⟨B,s,lab⟩ _ ⟨a,bad⟩
  exact MixedRows.recover b k x i (splitTruth d) n f test s p lab a bad

def tailRemainder : Prop :=
  finiteInputs ∧ t045.{0} ∧ t049.{0} ∧ t001.{0} ∧ mapDiagonals ∧ MixedRows.tailTest ∧
  anchors ∧ neutral ∧ longRuns ∧ (∀ x : Expr, diagEq x = (true=true)) ∧
  (∀ {k : Kind} (t : Construction k), diagEq t = leafTest t) ∧ zeroLaw

theorem tailCalibration {X : Type} (K : X → X → X → Prop) (e : X) :
    (archive ∧ t036.{0} ∧ t050.{1}) ↔ nameTest.{0} K ∧ tailRemainder := by
  refine Iff.trans (finiteCalibration K e) ?_
  constructor
  · rintro ⟨m,inp,nil,step,z,f,mixed,r⟩
    obtain ⟨d,g⟩ := (nameExact K e).mp m
    exact ⟨m,inp,nil,step,z,f,(mixedTailExact g d inp f).mp mixed,r⟩
  rintro ⟨m,inp,nil,step,z,f,test,r⟩
  obtain ⟨d,g⟩ := (nameExact K e).mp m
  exact ⟨m,inp,nil,step,z,f,(mixedTailExact g d inp f).mpr test,r⟩

#print axioms mixedTailExact
#print axioms tailRemainder
#print axioms tailCalibration
