namespace Concise.Front.Recovery
universe u_1

/-- Only the types of the archived proofs enter these declarations. -/
def constantRule : Prop := oldType% Concise.CompatibleLogic.coordinateSubspace_empty._simp_1_2
def derivation : Prop := oldType% Concise.ConstructiveScope.derivation
def complete : Prop := oldType% Concise.ConstructiveScope.complete

def two : Prop := constantRule.{1} ∧ divisionRule.{0}

theorem positive (h : two) (P : Prop) (nn : ¬¬P) : P := by
  have e : (∀ _ : PLift P, P) = P :=
    divisionEquality h.2 (fun k => nn (fun p => k (@h.1 P (PLift P) ⟨⟨p⟩⟩)))
  exact Eq.mp e (fun p => p.down)

theorem search (h : two) : derivation ∧ complete :=
  ⟨fun φ hs hc ρ t => positive h _ (ConstructiveScope.scClean_weak φ hs hc ρ t),
   fun φ hc hs ρ t => positive h _ (ConstructiveScope.scClean_complete_weak φ hc hs ρ t)⟩

def denial (P : Prop) := ∀ _ : PLift P, False

theorem present (h : constantRule.{1}) {P : Prop} (p : P) : denial P = False :=
  @h False (PLift P) ⟨⟨p⟩⟩

theorem read (h : two) (P : Prop) : denial (denial P) ↔ P :=
  ⟨fun v => positive h P (fun q => v ⟨fun p => q p.down⟩),fun p v => v.down ⟨p⟩⟩

/-- A test on equivalence classes needs literal equality of *outputs*.
    Two applications of the same constant quantifier suffice. -/
theorem compare (h : two) {P Q : Prop} (pq : P ↔ Q) :
    denial (denial P) = denial (denial Q) := by
  apply divisionEquality h.2
  intro no
  have np : ¬P := fun p =>
    no (congrArg denial ((present h.1 p).trans (present h.1 (pq.mp p)).symm))
  have nq : ¬Q := fun q => np (pq.mpr q)
  exact no ((present h.1 (P:=denial P) (fun p => np p.down)).trans
    (present h.1 (P:=denial Q) (fun q => nq q.down)).symm)

theorem reflect (h : two) {A : Type} [s : Setoid A] {x y : A}
    (cls : Quot.mk s.r x = Quot.mk s.r y) : x ≈ y := by
  let test := fun z => denial (denial (x ≈ z))
  have equal : ∀ a b, s.r a b → test a = test b :=
    fun _ _ r => compare h ⟨fun p => Setoid.trans p r,fun p => Setoid.trans p (Setoid.symm r)⟩
  have same : test x = test y := congrArg (Quot.lift test equal) cls
  exact (read h _).mp (Eq.mp same ((read h _).mpr (Setoid.refl _)))

theorem distinct (h : two) : separatesConstants :=
  directComplex.mp (fun e => discriminate (reflect h e))

theorem geometry (h : two) : pointConclusion ∧ chartConclusion ∧ momentConclusion ∧ metricConclusion :=
  ⟨fun _ e => distinct h (congrFun e 0),chartBoundary.mpr (distinct h),
    fun _ e => distinct h (congrFun e 0),fun _ e => distinct h (congrFun e 0)⟩

theorem update (f : functionRule.{1,1}) :
    parameterConclusion ∧ frameConclusion ∧ returnConclusion ∧ tailConclusion := by
  have ext : typeExt := fun {_ _ _ _} p => ruleExt f p
  have u := assignmentConsequence ext
  exact ⟨parameterBoundary.mpr u,frameBoundary.mpr u,returnBoundary.mpr u,tailConsequence ext⟩

theorem reduction :
    (two ∧ functionRule.{1,1}) ↔
    (two ∧ functionRule.{1,1}) ∧ derivation ∧ complete ∧ residual := by
  refine ⟨?_,And.left⟩
  rintro ⟨h,f⟩
  obtain ⟨a,b⟩ := search h
  obtain ⟨p,c,m,n⟩ := geometry h
  obtain ⟨u,v,w,t⟩ := update f
  exact ⟨⟨h,f⟩,a,b,u,v,w,p,c,m,n,t⟩

end Concise.Front.Recovery
