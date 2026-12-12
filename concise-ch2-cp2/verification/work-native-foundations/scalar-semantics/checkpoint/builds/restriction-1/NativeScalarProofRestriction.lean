import NativeJointBooleanChecker
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeScalarProofRestriction
open NativeJointSyntax NativeJointElaboration NativeJointExtensible

def allRules (test : A → Bool) : Proof A → Bool
  | .rule r => test r
  | .hyp _ | .truth | .eqRefl | .beta | .fstPair | .sndPair => true
  | .absurd p | .conjLeft _ p | .conjRight _ p | .impIntro p
  | .allIntro p | .allElim _ _ _ p | .exIntro _ p | .eqSymm p | .funExt p => allRules test p
  | .conjIntro p q | .impElim _ p q | .exElim _ _ p q | .eqTrans _ p q
  | .eqSubst _ _ _ _ p q | .prodExt p q => allRules test p && allRules test q

/-- Changing inference on unused rule payloads cannot change this proof's check. -/
theorem checkTyped_eq (test : A → Bool) (left right : RuleInference A)
    (h : ∀ Γ Δ code, test code = true → left Γ Δ code = right Γ Δ code) (proof : Proof A) :
    ∀ Γ Δ p, allRules test proof = true →
      NativeJointBooleanChecker.checkTyped left Γ Δ p proof =
        NativeJointBooleanChecker.checkTyped right Γ Δ p proof := by
  induction proof <;> intros <;>
    simp_all only [allRules,Bool.and_eq_true,NativeJointBooleanChecker.checkTyped]

theorem check_eq (test : A → Bool) (left right : RuleInference A)
    (h : ∀ Γ Δ code, test code = true → left Γ Δ code = right Γ Δ code)
    (proof : Proof A) (formula : Formula) (hp : allRules test proof = true) :
    NativeJointBooleanChecker.check left proof formula = NativeJointBooleanChecker.check right proof formula := by
  unfold NativeJointBooleanChecker.check NativeJointBooleanChecker.provided
  split
  · rfl
  · exact checkTyped_eq test left right h proof _ _ _ hp

end Concise.NativeScalarProofRestriction
