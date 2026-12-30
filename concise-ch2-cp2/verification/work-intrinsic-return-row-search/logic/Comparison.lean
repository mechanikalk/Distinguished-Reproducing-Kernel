/- Insert after the pinned Boundary.lean in Concise.Front.Filter. -/

theorem mixedTailReduced (e : dependentExt.{0}) (d : eliminate)
    (b : t036.{0}) (k : t036.{1}) (i : t050.{1}) (f : mapDiagonals) :
    mixedLabels ↔ MixedRows.tailTest := by
  have x : ∀ {A : Type} {p q : A → Prop}, (∀ a, p a=q a) → p=q :=
    fun {_ _ _} w => e w
  constructor
  · intro m
    apply MixedRows.restrictTest b x
    intro A B s p lab yes no
    exact m A p ⟨B,s,lab⟩ yes no
  rintro test A p ⟨B,s,lab⟩ _ ⟨a,bad⟩
  exact MixedRows.recover b k x i (splitTruth d) f test s p lab a bad

theorem mixedTailExact (e : dependentExt.{0}) (d : eliminate) (h : finiteInputs)
    (f : mapDiagonals) : mixedLabels ↔ MixedRows.tailTest :=
  mixedTailReduced e d h.1 h.2.1 h.2.2.1 f

/-- All the untouched historical clauses are parameters here. -/
theorem mixedTailTransport {N A B C R : Prop} (names : N → eliminate ∧ dependentExt.{0}) :
    (N ∧ finiteInputs ∧ A ∧ B ∧ C ∧ mapDiagonals ∧ mixedLabels ∧ R) ↔
    (N ∧ finiteInputs ∧ A ∧ B ∧ C ∧ mapDiagonals ∧ MixedRows.tailTest ∧ R) := by
  constructor
  · rintro ⟨m,inp,nil,step,z,f,mixed,r⟩
    obtain ⟨d,g⟩ := names m
    exact ⟨m,inp,nil,step,z,f,(mixedTailExact g d inp f).mp mixed,r⟩
  rintro ⟨m,inp,nil,step,z,f,test,r⟩
  obtain ⟨d,g⟩ := names m
  exact ⟨m,inp,nil,step,z,f,(mixedTailExact g d inp f).mpr test,r⟩

def tailRemainder : Prop :=
  finiteInputs ∧ t045.{0} ∧ t049.{0} ∧ t001.{0} ∧ mapDiagonals ∧ MixedRows.tailTest ∧
  anchors ∧ neutral ∧ longRuns ∧ (∀ x : Expr, diagEq x = (true=true)) ∧
  (∀ {k : Kind} (t : Construction k), diagEq t = leafTest t) ∧ zeroLaw

theorem tailCalibration {X : Type} (K : X → X → X → Prop) (e : X) :
    (archive ∧ t036.{0} ∧ t050.{1}) ↔ nameTest.{0} K ∧ tailRemainder := by
  refine Iff.trans (finiteCalibration K e) ?_
  exact mixedTailTransport (nameExact K e).mp

#print axioms mixedTailReduced
#print axioms mixedTailExact
#print axioms mixedTailTransport
#print axioms tailRemainder
#print axioms tailCalibration
