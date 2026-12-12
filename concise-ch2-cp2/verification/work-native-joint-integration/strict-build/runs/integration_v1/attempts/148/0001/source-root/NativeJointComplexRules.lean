import NativeJointScalarReflectionSemantics
import NativeJointCombinedCore
import NativeJointSentenceSpecification

/-! The concrete rule system for the existing complex interpretation. Its
arithmetic interpretation obligations follow from the actual defined scalar
operations. This does not derive complex scalars from the compact datum. -/
noncomputable section
namespace Concise.NativeJointComplexRules
open NativeJointSyntax NativeJointTypedMeaning NativeJointExtensible
open NativeJointSentenceMeaning NativeJointScalarReflectionSemantics
open NativeJointCombinedCore
universe u

def interpretation : ComplexInterpretation (Scalar := LiftedScalar.{u}) complexOps where
  readout := ULift.down
  injective := by
    intro x y h
    cases x
    cases y
    cases h
    rfl
  map_zero := rfl
  map_one := rfl
  map_neg := fun _ => rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_inv := fun _ => rfl
  map_star := fun _ => rfl

theorem rules_sound (Index : Type u) : RuleSound (Index := Index) complexOps inferRule :=
  NativeJointRuleUnion.sound complexOps _ _ (NativeJointScalarReflectionSemantics.ruleSound interpretation)
    (NativeJointRuleUnion.sound complexOps _ _
      (NativeJointNormalizationInference.inferRule_sound complexOps)
      (NativeJointComputationInference.inferRule_sound complexOps))

theorem checked_sound (Index : Type u) (proof : Proof RuleCode) (formula : Formula)
    (h : check proof formula = true) : RawHolds (Index := Index) complexOps .nil formula :=
  NativeJointExtensible.check_sound complexOps (rules_sound Index) proof formula h

/-- An actually accepted certificate for the unchanged joint sentence would
prove the complete original specification; no such certificate is assumed here. -/
theorem checked_sentence_implies_source (Index : Type u) (proof : Proof RuleCode)
    (h : check proof NativeJointSentence.sentence = true) :
    ∀ (compact : Bool) (s : Drk.FPL.GlobalReturnSuccessor.State compact Index),
      Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s →
        ∃! y, Drk.FPL.ReproductiveSpecificationSymmetry.Specification s y :=
  (rawHolds_sentence_iff_source Index).mp (checked_sound Index proof _ h)

end Concise.NativeJointComplexRules
