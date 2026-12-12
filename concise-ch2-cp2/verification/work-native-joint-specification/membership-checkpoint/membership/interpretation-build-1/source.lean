import NativeJointScalarReflectionSemantics
import NativeJointCombinedCore
import NativeJointFiniteInference
import Concise.NativeGeometryInterpretation

/-! The typed language interpreted on actual scalar sections. Scalar equality is
whole-section equality and scalar binders cover every scalar section. The
complex readout and its laws remain explicit; no primitive foundation is claimed. -/
noncomputable section
namespace Concise.NativeJointSectionInterpretation
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open Drk.FPL.GlobalReturnSuccessor
open NativeJointSyntax NativeJointTypedMeaning NativeJointElaboration NativeJointExtensible

abbrev Scalar (compact : Bool) :=
  {f : sectionSpan compact // NativeGeometryInterpretation.ScalarSection f}

def ofComplex (compact : Bool) (c : ℂ) : Scalar compact :=
  ⟨scalarSection compact c, c, rfl⟩

def readout {compact : Bool} (f : Scalar compact) : ℂ := readOrigin f.val

theorem readout_ofComplex (compact : Bool) (c : ℂ) : readout (ofComplex compact c) = c :=
  readOrigin_scalarSection compact c

theorem ofComplex_readout {compact : Bool} (f : Scalar compact) :
    ofComplex compact (readout f) = f := by
  apply Subtype.ext
  obtain ⟨c, hc⟩ := f.property
  change scalarSection compact (readOrigin f.val) = f.val
  rw [hc, readOrigin_scalarSection]

theorem readout_injective (compact : Bool) : Function.Injective (@readout compact) := by
  intro f g h
  rw [← ofComplex_readout f, ← ofComplex_readout g, h]

def ops (compact : Bool) : ScalarOps (Scalar compact) where
  zero := ofComplex compact 0
  one := ofComplex compact 1
  neg x := ofComplex compact (-readout x)
  add x y := ofComplex compact (readout x + readout y)
  mul x y := ofComplex compact (readout x * readout y)
  inv x := ofComplex compact (readout x)⁻¹
  star x := ofComplex compact (star (readout x))

def interpretation (compact : Bool) :
    NativeJointScalarReflectionSemantics.ComplexInterpretation (ops compact) where
  readout := readout
  injective := readout_injective compact
  map_zero := readout_ofComplex compact 0
  map_one := readout_ofComplex compact 1
  map_neg := fun x => readout_ofComplex compact (-readout x)
  map_add := fun x y => readout_ofComplex compact (readout x + readout y)
  map_mul := fun x y => readout_ofComplex compact (readout x * readout y)
  map_inv := fun x => readout_ofComplex compact (readout x)⁻¹
  map_star := fun x => readout_ofComplex compact (star (readout x))

abbrev RuleCode := Sum NativeJointCombinedCore.RuleCode NativeJointFiniteInference.RuleCode
abbrev inferRule : RuleInference RuleCode :=
  NativeJointRuleUnion.infer NativeJointCombinedCore.inferRule NativeJointFiniteInference.inferRule

theorem rules_sound (compact : Bool) (Index : Type) :
    RuleSound (Index := Index) (ops compact) inferRule :=
  NativeJointRuleUnion.sound (ops compact) _ _
    (NativeJointRuleUnion.sound (ops compact) _ _
      (NativeJointScalarReflectionSemantics.ruleSound (interpretation compact))
      (NativeJointRuleUnion.sound (ops compact) _ _
        (NativeJointNormalizationInference.inferRule_sound (ops compact))
        (NativeJointComputationInference.inferRule_sound (ops compact))))
    (NativeJointFiniteInference.inferRule_sound (ops compact))

def NativeHolds (compact : Bool) (Index : Type) (formula : Formula) : Prop :=
  RawHolds (Index := Index) (ops compact) .nil formula

theorem scalar_equality {compact : Bool} (a b : Scalar compact) : a = b ↔ a.val = b.val :=
  ⟨congrArg Subtype.val, Subtype.ext⟩

theorem all_scalar_sections (compact : Bool) (Index : Type) {Γ : List Ty}
    (body : TypedFormula (.scalar :: Γ)) (env : Env (Scalar compact) Index Γ) :
    evalFormula (ops compact) (.all .scalar body) env ↔
      ∀ f : sectionSpan compact, ∀ hf : NativeGeometryInterpretation.ScalarSection f,
        evalFormula (ops compact) body (.cons ⟨f, hf⟩ env) := by
  constructor
  · intro h f hf
    exact h ⟨f, hf⟩
  · intro h f
    exact h f.val f.property

end Concise.NativeJointSectionInterpretation
