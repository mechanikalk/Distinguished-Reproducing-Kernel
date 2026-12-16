import NativeJointSpecificationSoundness

/-! The existing scalar-rule interface also has a real interpretation, with
star equal to the identity. This is a diagnostic of the internal scalar-law
interface, not a second full CH² geometry or a primitive uniqueness claim.
It does not preclude obtaining a complex structure or extension from geometric
quarter-turns on a real carrier. Both models here use the imported real/complex
substrate; no foundational bootstrap or fixed joint certificate is assumed. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace Concise.NativeJointRealScalarDiagnostic
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeJointScalarReflectionSemantics

def realOps : ScalarOps ℝ where
  zero := 0
  one := 1
  neg := Neg.neg
  add := HAdd.hAdd
  mul := HMul.hMul
  inv := Inv.inv
  star := id

def realInterpretation : ComplexInterpretation realOps where
  readout := fun x => (x : ℂ)
  injective := Complex.ofReal_injective
  map_zero := Complex.ofReal_zero
  map_one := Complex.ofReal_one
  map_neg := Complex.ofReal_neg
  map_add := Complex.ofReal_add
  map_mul := Complex.ofReal_mul
  map_inv := Complex.ofReal_inv
  map_star := fun x => (Complex.conj_ofReal x).symm

def complexOps : ScalarOps ℂ where
  zero := 0
  one := 1
  neg := Neg.neg
  add := HAdd.hAdd
  mul := HMul.hMul
  inv := Inv.inv
  star := star

def complexInterpretation : ComplexInterpretation complexOps where
  readout := id
  injective := fun _ _ h => h
  map_zero := rfl
  map_one := rfl
  map_neg := fun _ => rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_inv := fun _ => rfl
  map_star := fun _ => rfl

theorem real_combined_rules_sound (Index : Type) :
    NativeJointExtensible.RuleSound (Index := Index) realOps NativeJointCombinedCore.inferRule :=
  NativeJointAdjointCertificateMeaning.rules_sound realOps realInterpretation

theorem real_finite_rules_sound (Index : Type) :
    NativeJointExtensible.RuleSound (Index := Index) realOps
      NativeJointSpecificationSoundness.inferRule :=
  NativeJointFiniteAdjointCertificateMeaning.rules_sound realOps realInterpretation

theorem complex_finite_rules_sound (Index : Type) :
    NativeJointExtensible.RuleSound (Index := Index) complexOps
      NativeJointSpecificationSoundness.inferRule :=
  NativeJointFiniteAdjointCertificateMeaning.rules_sound complexOps complexInterpretation

/-- Conditional on an arbitrary accepted proof, with every original input
condition still present inside the full generic sentence. -/
theorem real_whole_sentence_of_accepted (Index : Type)
    (proof : NativeJointSpecificationSoundness.P)
    (h : NativeJointBooleanChecker.check NativeJointSpecificationSoundness.inferRule
      proof NativeJointSentence.sentence = true) :
    NativeJointGenericSentence.Sentence realOps Index :=
  NativeJointSpecificationSoundness.generic_of_accepted realOps realInterpretation proof h

theorem complex_whole_sentence_of_accepted (Index : Type)
    (proof : NativeJointSpecificationSoundness.P)
    (h : NativeJointBooleanChecker.check NativeJointSpecificationSoundness.inferRule
      proof NativeJointSentence.sentence = true) :
    NativeJointGenericSentence.Sentence complexOps Index :=
  NativeJointSpecificationSoundness.generic_of_accepted complexOps complexInterpretation proof h

theorem no_real_square_neg_one : ¬ ∃ x : ℝ, x * x = -1 := by
  rintro ⟨x, h⟩
  have hx := mul_self_nonneg x
  rw [h] at hx
  exact (not_le_of_gt (neg_lt_zero.mpr (zero_lt_one : (0 : ℝ) < 1))) hx

theorem complex_square_neg_one : ∃ x : ℂ, x * x = -1 :=
  ⟨Complex.I, Complex.I_mul_I⟩

/-- Even the indicated smaller operation signature rules out a bijective
identification of these scalar carriers. This says nothing about extensions
or real representations of complex linear geometry. -/
theorem no_bijective_operation_identification (f : ℝ → ℂ)
    (hf : Function.Bijective f) (_hzero : f 0 = 0) (hone : f 1 = 1)
    (hneg : ∀ x, f (-x) = -f x) (hmul : ∀ x y, f (x * y) = f x * f y) : False := by
  obtain ⟨x, hx⟩ := hf.2 Complex.I
  apply no_real_square_neg_one
  refine ⟨x, hf.1 ?_⟩
  calc
    f (x * x) = f x * f x := hmul x x
    _ = -1 := by rw [hx, Complex.I_mul_I]
    _ = f (-1) := by rw [hneg, hone]

theorem real_readout_not_surjective : ¬ Function.Surjective realInterpretation.readout := by
  intro h
  exact no_bijective_operation_identification realInterpretation.readout
    ⟨realInterpretation.injective, h⟩ realInterpretation.map_zero realInterpretation.map_one
    realInterpretation.map_neg realInterpretation.map_mul

def imaginaryUnitSentence : Formula :=
  .ex .scalar (.eq (.mul (.bound 0) (.bound 0)) (.neg .one))

def imaginaryUnitTyped : TypedFormula [] :=
  .ex .scalar (.eq (.mul (.bound .zero) (.bound .zero)) (.neg .one))

theorem imaginary_unit_elaborates :
    elaborateFormula [] imaginaryUnitSentence = some imaginaryUnitTyped := rfl

theorem imaginary_unit_meaning (ops : ScalarOps Scalar) (Index : Type) :
    RawHolds (Index := Index) ops .nil imaginaryUnitSentence ↔
      ∃ x : Scalar, ops.mul x x = ops.neg ops.one := by
  constructor
  · rintro ⟨p, hp, h⟩
    rw [imaginary_unit_elaborates] at hp
    cases hp
    exact h
  · intro h
    exact ⟨imaginaryUnitTyped, imaginary_unit_elaborates, h⟩

theorem real_imaginary_unit_false (Index : Type) :
    ¬ RawHolds (Index := Index) realOps .nil imaginaryUnitSentence := by
  intro h
  exact no_real_square_neg_one ((imaginary_unit_meaning realOps Index).mp h)

theorem complex_imaginary_unit_true (Index : Type) :
    RawHolds (Index := Index) complexOps .nil imaginaryUnitSentence :=
  (imaginary_unit_meaning complexOps Index).mpr complex_square_neg_one

/-- The shared rules cannot certify a scalar root of -1, since they are sound
in the real interpretation. This is a particular missing scalar statement,
not a general claim about the possibility of geometric bootstrapping. -/
theorem no_accepted_imaginary_unit (proof : NativeJointSpecificationSoundness.P) :
    NativeJointBooleanChecker.check NativeJointSpecificationSoundness.inferRule
      proof imaginaryUnitSentence ≠ true := by
  intro h
  exact real_imaginary_unit_false PEmpty
    (NativeJointBooleanChecker.check_sound realOps (real_finite_rules_sound PEmpty)
      proof imaginaryUnitSentence h)

end Concise.NativeJointRealScalarDiagnostic
