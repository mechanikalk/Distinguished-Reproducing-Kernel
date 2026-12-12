import NativeJointRelationUniquenessCertificate
import NativeJointGenericSentence

/-! Exact generic meaning of the two raw uniqueness certificates. The scalar
operations and index carrier remain arbitrary; no complex interpretation is
needed. These are uniqueness statements conditional on their displayed data,
not existence or uniqueness of a primitive mathematical realization. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointUniquenessMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointExtensible
open NativeJointGenericSentence
open NativeJointOutputUniquenessCertificate (P inferRule)
universe u
variable {Scalar Index : Type u}

def FullFieldsUnique (ops : ScalarOps Scalar) : Prop :=
  ∀ (face : ULift.{u} Bool) (s : State (Scalar := Scalar) (Index := Index))
      (mu : Point (Scalar := Scalar) (Index := Index))
      (left right : Output (Scalar := Scalar) (Index := Index)),
    Generated ops face.down s → Fields ops face.down s left mu →
      Fields ops face.down s right mu → left = right

def FullRelationUnique (ops : ScalarOps Scalar) : Prop :=
  ∀ (face : ULift.{u} Bool) (s : State (Scalar := Scalar) (Index := Index))
      (mu : Point (Scalar := Scalar) (Index := Index))
      (left right : Output (Scalar := Scalar) (Index := Index)),
    Generated ops face.down s → (∀ nu, Companion ops s nu → nu = mu) →
      Relation ops face.down s left → Relation ops face.down s right → left = right

def fieldsTyped : TypedFormula [] :=
  (elaborateFormula [] NativeJointOutputUniquenessCertificate.sentence).getD .falsity
def relationTyped : TypedFormula [] :=
  (elaborateFormula [] NativeJointRelationUniquenessCertificate.sentence).getD .falsity

theorem fields_elaborates : elaborateFormula [] NativeJointOutputUniquenessCertificate.sentence =
    some fieldsTyped := by rfl
theorem relation_elaborates : elaborateFormula [] NativeJointRelationUniquenessCertificate.sentence =
    some relationTyped := by rfl

theorem fields_meaning (ops : ScalarOps Scalar) :
    RawHolds (Index := Index) ops .nil NativeJointOutputUniquenessCertificate.sentence ↔
      FullFieldsUnique (Index := Index) ops := by
  constructor
  · rintro ⟨p, hp, h⟩
    rw [fields_elaborates] at hp
    cases hp
    exact h
  · intro h
    exact ⟨fieldsTyped, fields_elaborates, h⟩

theorem relation_meaning (ops : ScalarOps Scalar) :
    RawHolds (Index := Index) ops .nil NativeJointRelationUniquenessCertificate.sentence ↔
      FullRelationUnique (Index := Index) ops := by
  constructor
  · rintro ⟨p, hp, h⟩
    rw [relation_elaborates] at hp
    cases hp
    exact h
  · intro h
    exact ⟨relationTyped, relation_elaborates, h⟩

theorem rules_sound (ops : ScalarOps Scalar) : RuleSound (Index := Index) ops inferRule := by
  intro Γ Δ code
  cases code

theorem fields_of_accepted (ops : ScalarOps Scalar) (proof : P)
    (h : check inferRule proof NativeJointOutputUniquenessCertificate.sentence = true) :
    FullFieldsUnique (Index := Index) ops :=
  (fields_meaning ops).mp (check_sound ops (rules_sound ops) proof _ h)

theorem relation_of_accepted (ops : ScalarOps Scalar) (proof : P)
    (h : check inferRule proof NativeJointRelationUniquenessCertificate.sentence = true) :
    FullRelationUnique (Index := Index) ops :=
  (relation_meaning ops).mp (check_sound ops (rules_sound ops) proof _ h)

theorem fields_unique (ops : ScalarOps Scalar) : FullFieldsUnique (Index := Index) ops :=
  fields_of_accepted ops NativeJointOutputUniquenessCertificate.certificate
    NativeJointOutputUniquenessCertificate.accepted

theorem relation_unique (ops : ScalarOps Scalar) : FullRelationUnique (Index := Index) ops :=
  relation_of_accepted ops NativeJointRelationUniquenessCertificate.certificate
    NativeJointRelationUniquenessCertificate.accepted

end Concise.NativeJointUniquenessMeaning
