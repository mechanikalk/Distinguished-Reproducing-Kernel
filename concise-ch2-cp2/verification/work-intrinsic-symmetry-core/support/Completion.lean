namespace Concise.Front

universe u_1 u_2

def completedEquality : Prop := oldType% CauSeq.Completion.mk_eq
def completedZero : Prop := oldType% CauSeq.Completion.mk_eq_zero
def completedEmbedding : Prop := oldType% CauSeq.Completion.ofRat_injective
def completedRing : Prop := oldType% CauSeq.Completion.Cauchy.instNonTrivial
def completedDivision : Prop := oldType% CauSeq.Completion.Cauchy.divisionRing._proof_7
def completedField : Prop := oldType% CauSeq.Completion.Cauchy.field._proof_6

/-- Each tolerance admits a constructive test of a failed estimate
    after a cutoff. This only needs an absolute value on a ring. -/
theorem vanishingStable {F : Type u_1} {R : Type u_2} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Ring R] {v : R → F} [IsAbsoluteValue v]
    {a : CauSeq R v} (h : ¬¬ a.LimZero) : a.LimZero := by
  intro ε p
  obtain ⟨δ,q,e⟩ := splitRadius p
  obtain ⟨k,t⟩ := pairClose a.2 q
  refine ⟨k, fun n hn => lt_of_not_ge ?_⟩
  intro bad
  apply h
  intro yes
  obtain ⟨j,w⟩ := yes δ q
  have low := t n hn (k+j) (Nat.le_add_right _ _)
  have high := closeSum v e low (w (k+j) (Nat.le_add_left j k))
  rw [sub_add_cancel] at high
  exact not_lt_of_ge bad high

theorem completedExact (h : quotientRules) : completedEquality.{0,0} := by
  intro F f₁ f₂ f₃ R r v iv a b
  have t := @quotientDouble h (CauSeq R v) inferInstance a b
  exact ⟨fun p => vanishingStable (t.mp p), fun p => t.mpr (fun no => no p)⟩

theorem completedAtZero (e : completedEquality.{u_1,u_2}) : completedZero.{u_1,u_2} := by
  intro F f₁ f₂ f₃ R r v iv a
  exact (@e F f₁ f₂ f₃ R r v iv a 0).trans vanishIff

theorem completedFaithfully (e : completedEquality.{u_1,u_2}) : completedEmbedding.{u_1,u_2} := by
  intro F f₁ f₂ f₃ R r v iv a b t
  exact (@constantSame F R f₁ f₂ f₃ r v iv a b).mp
    ((@e F f₁ f₂ f₃ R r v iv (CauSeq.const v a) (CauSeq.const v b)).mp t)

theorem nontrivialCompletion (j : completedEmbedding.{u_1,u_2}) : completedRing.{u_1,u_2} := by
  intro F f₁ f₂ f₃ R r v iv nz
  obtain ⟨x,y,d⟩ := @exists_pair_ne R nz
  exact ⟨⟨_,_,fun e => d (@j F f₁ f₂ f₃ R r v iv x y e)⟩⟩

theorem divisionCompletion (n : completedRing.{u_1,u_2}) : completedDivision.{u_2,u_1} := by
  intro F f₁ f₂ f₃ R r v iv
  exact @n F f₁ f₂ f₃ R r.toRing v iv r.toNontrivial

theorem fieldCompletion (n : completedDivision.{u_2,u_1}) : completedField.{u_2,u_1} := by
  intro F f₁ f₂ f₃ R r v iv
  exact @n F f₁ f₂ f₃ R r.toDivisionRing v iv

theorem sixCompletionLaws (h : quotientRules) :
    completedEquality.{0,0} ∧ completedZero.{0,0} ∧ completedEmbedding.{0,0} ∧
      completedRing.{0,0} ∧ completedDivision.{0,0} ∧ completedField.{0,0} ∧ residual := by
  have e : completedEquality.{0,0} := completedExact h
  have j : completedEmbedding.{0,0} := @completedFaithfully.{0,0} (@e)
  have n : completedRing.{0,0} := @nontrivialCompletion.{0,0} (@j)
  have m : completedDivision.{0,0} := @divisionCompletion.{0,0} (@n)
  have ext : dependentExt.{0} := sectionsFromBinary h.2.2
  have s := reducedRules h.1 (fun {_ _ _ _} p => ext p) (splitFromWeak (division_weak h.2.1 ext))
  exact ⟨@e,@completedAtZero.{0,0} (@e),@j,@n,@m,@fieldCompletion.{0,0} (@m),s.2.2⟩

end Concise.Front
