import NativeJointSentenceMeaning
import NativeJointSentenceStaged

/-! Kernel-checked reduction of the exact closed AST through the generic
elaborator and evaluator. Staging only caches syntax, and asserts no truth. -/
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
namespace Concise.NativeJointSentenceMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
universe u

theorem sentenceMeaning_literal (Index : Type u) :
    sentenceMeaning Index ↔ LiteralSentence Index := by
  have hc : ofWellFormed [] NativeJointSentence.sentence NativeJointSentence.sentence_well_formed =
      NativeJointSentenceStaged.sentence := by
    simp only [ofWellFormed, NativeJointSentenceStaged.elaborates, Option.get_some]
  unfold sentenceMeaning interpretFormula
  rw [hc]
  constructor
  · intro h ⟨face⟩ s hs
    cases face with
    | false =>
      have hs' := h ⟨false⟩ s ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
      obtain ⟨y, ⟨hyg, hsa, v, hv, hk, hki, hp, hd, hc⟩, hu⟩ := hs'
      refine ⟨y, ⟨hyg, hsa, v, hv, hk, hki, hp, hd, hc⟩, ?_⟩
      intro z hz
      obtain ⟨hzg, hza, w, hw, hzk, hzki, hzp, hzd, hzc⟩ := hz
      exact hu z ⟨hzg, hza, w, hw, hzk, hzki, hzp, hzd, hzc⟩
    | true =>
      have hs' := h ⟨true⟩ s ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
      obtain ⟨y, ⟨hyg, hsa, v, hv, hk, hki, hp, hd, hc⟩, hu⟩ := hs'
      refine ⟨y, ⟨hyg, hsa, v, hv, hk, hki, hp, hd, hc⟩, ?_⟩
      intro z hz
      obtain ⟨hzg, hza, w, hw, hzk, hzki, hzp, hzd, hzc⟩ := hz
      exact hu z ⟨hzg, hza, w, hw, hzk, hzki, hzp, hzd, hzc⟩
  · intro h ⟨face⟩ s hs
    cases face with
    | false =>
      have hs' := h ⟨false⟩ s ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
      obtain ⟨y, ⟨hyg, hsa, v, hv, hk, hki, hp, hd, hc⟩, hu⟩ := hs'
      refine ⟨y, ⟨hyg, hsa, v, hv, hk, hki, hp, hd, hc⟩, ?_⟩
      intro z hz
      obtain ⟨hzg, hza, w, hw, hzk, hzki, hzp, hzd, hzc⟩ := hz
      exact hu z ⟨hzg, hza, w, hw, hzk, hzki, hzp, hzd, hzc⟩
    | true =>
      have hs' := h ⟨true⟩ s ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
      obtain ⟨y, ⟨hyg, hsa, v, hv, hk, hki, hp, hd, hc⟩, hu⟩ := hs'
      refine ⟨y, ⟨hyg, hsa, v, hv, hk, hki, hp, hd, hc⟩, ?_⟩
      intro z hz
      obtain ⟨hzg, hza, w, hw, hzk, hzki, hzp, hzd, hzc⟩ := hz
      exact hu z ⟨hzg, hza, w, hw, hzk, hzki, hzp, hzd, hzc⟩

end Concise.NativeJointSentenceMeaning
