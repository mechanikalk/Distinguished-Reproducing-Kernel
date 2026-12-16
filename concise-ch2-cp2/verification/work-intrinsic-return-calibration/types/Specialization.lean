/- Inserted after the archived signatures and Calibration.lean by replay.py. -/
namespace Concise.Front.Calibration

theorem historicalRow (x : Fin 3 → Complex) :
    row 1 (x 1) (x 2) = HermitianCycles.affineLift (TrianglePhase.affineTail x) := by
  delta row HermitianCycles.affineLift TrianglePhase.affineTail Matrix.vecCons Matrix.vecEmpty
    Fin.cons Fin.cases prepend Fin.induction Fin.induction.go prepend.go
  rfl

theorem historicalTail :
    (∀ x : Fin 3 → Complex, x 0 = 1 → row 1 (x 1) (x 2) = x) ↔ tailConclusion :=
  ⟨fun h x a => (historicalRow x).symm.trans (h x a),
    fun h x a => (historicalRow x).trans (h x a)⟩

theorem eight : uniqueReturn (0:Complex) 1 ↔ residual :=
  ⟨fun h => let k := returnCriterion.mp h
            residualReduction.mpr ⟨k.1,k.2.1,historicalTail.mp k.2.2⟩,
   fun h => let k := residualReduction.mp h
            returnCriterion.mpr ⟨k.1,k.2.1,historicalTail.mpr k.2.2⟩⟩

theorem four : attainable (0:Complex) 1 ↔
    parameterConclusion ∧ frameConclusion ∧ returnConclusion ∧ tailConclusion := by
  constructor
  · intro h
    obtain ⟨p,t⟩ := existenceCriterion.mp h
    exact ⟨parameterBoundary.mpr p,frameBoundary.mpr p,returnBoundary.mpr p,historicalTail.mp t⟩
  · exact fun h => existenceCriterion.mpr ⟨parameterBoundary.mp h.1,historicalTail.mpr h.2.2.2⟩

theorem one : oneTest (0:Complex) 1 ↔ chartConclusion :=
  oneTestIff.trans (readingsCriterion.trans chartBoundary.symm)

theorem storedTest : oneTest (0:Complex) 1 ↔ directSeparation :=
  oneTestIff.trans (readingsCriterion.trans directComplex.symm)

theorem nonzero : oneTest (0:Complex) 1 →
    pointConclusion ∧ chartConclusion ∧ momentConclusion ∧ metricConclusion := by
  intro h
  have sep := readingsCriterion.mp (oneTestIff.mp h)
  exact ⟨fun _ e => sep (congrFun e 0),one.mp h,
    fun _ e => sep (congrFun e 0),fun _ e => sep (congrFun e 0)⟩

theorem together : residual ↔ oneTest (0:Complex) 1 ∧ attainable (0:Complex) 1 := by
  constructor
  · intro h
    obtain ⟨t,r⟩ := splitReturn.mp (eight.mpr h)
    exact ⟨t,reflectIff.mp r⟩
  · exact fun h => eight.mp (splitReturn.mpr ⟨h.1,reflectIff.mpr h.2⟩)

/-- The original universal quantifier works without any additional law for
    bodies that depend only on the readings of an assignment. -/
theorem observedBody (indices : List Nat) (body : (Nat → Complex) → Prop)
    (invariant : ∀ f g, (∀ i, f i = g i) → body f → body g)
    (ρ : Nat → Complex) (h : NativeUniquePairSemantics.allParameters indices body ρ) : body ρ := by
  induction indices generalizing ρ with
  | nil => exact h
  | cons i l ih =>
    exact invariant (Function.update ρ i (ρ i)) ρ (unchanged ρ i) (ih _ (h (ρ i)))

end Concise.Front.Calibration
