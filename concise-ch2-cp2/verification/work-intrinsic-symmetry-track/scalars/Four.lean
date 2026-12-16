namespace Concise.Front
universe u_1

def operations : Prop :=
  consLaw.{u_1} ∧ mapLaw.{u_1,u_1} ∧ eraseLaw.{u_1} ∧ unionLaw.{u_1}

theorem permutationRules (r : relationSound.{u_1+1}) : operations.{u_1} := by
  refine ⟨?_,?_,?_,?_⟩
  · intro A a x y h
    exact r (List.Perm.cons a h)
  · intro A B f x y h
    exact r (mappingPerm f h)
  · intro A d a x y h
    exact r (erasingPerm a h)
  · intro A d x y z w h k
    exact r ((unionFirst h y).trans (unionSecond z k))

def retained : Prop :=
  unaryCompatibility.{1,1} ∧ memLaw.{0} ∧ nodupLaw.{0} ∧ orderTarget

def accessible : Prop :=
  retained ∧ binaryCompatibility.{1,1,1} ∧ sectionPackage.{0} ∧ linearPackage.{0} ∧
    operations.{0} ∧ chartConclusion

/-- Two of the 23 suffice for 19 more and for all eight arithmetic
    statements. The two remaining multiset proposition equalities
    play no role in the deduction. -/
theorem twoRules (u : unaryCompatibility.{1,1}) (o : orderTarget) :
    binaryCompatibility.{1,1,1} ∧ sectionPackage.{0} ∧ linearPackage.{0} ∧
    operations.{0} ∧ chartConclusion ∧ classTest ∧ readSequences ∧ residual := by
  have uni : relationSound.{1} := unaryBoundary.mp u
  have bi : binaryCompatibility.{1,1,1} := binaryBoundary.mpr (relationImpliesSetoid uni)
  have ext : dependentExt.{0} := sectionsFromBinary bi
  have sections := sectionPackageExact.mpr ext
  have tests := orderEight o sections.1
  exact ⟨bi,sections,linearConsequence ext,permutationRules uni,tests.2.2.2.2.2.2.1,tests⟩

theorem fourRules : retained ↔ accessible ∧ classTest ∧ readSequences ∧ residual := by
  refine ⟨?_,fun h => h.1.1⟩
  intro h
  obtain ⟨b,s,l,m,c,t⟩ := twoRules h.1 h.2.2.2
  exact ⟨⟨h,b,s,l,m,c⟩,t⟩

end Concise.Front
