import NativeJointRelationModel
import NativeSpecificationAssembly

/-! The ordinary interpretation of the complete joint sentence follows from
arbitrary accepted companion and expansion proofs. This remains external Lean
assembly; it is not a proof certificate for the joint sentence itself. -/
noncomputable section
namespace Concise.NativeJointExternalAssembly

theorem sentence_of_accepted (c : NativeUniquePairCore.Certificate)
    (hc : NativeUniquePairCore.check c NativeCompanionCore.problem = true)
    (p : Bool → NativeEqualityCore.Proof)
    (hp : ∀ compact, NativeFiniteSumCore.check (p compact)
      (NativeExpansionCore.problem compact) = true) (Index : Type*) :
    NativeJointRelationModel.Sentence Index := by
  apply (NativeJointRelationModel.sentence_iff Index).mpr
  intro compact s hs
  exact NativeSpecificationAssembly.exists_unique_of_accepted
    c hc compact (p compact) (hp compact) s hs

end Concise.NativeJointExternalAssembly
