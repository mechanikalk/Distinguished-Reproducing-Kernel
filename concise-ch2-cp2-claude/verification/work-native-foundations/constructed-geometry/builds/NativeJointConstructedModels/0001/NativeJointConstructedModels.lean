import NativeJointConstructedKernelBases
import NativeScalarJointMeaning

/-! Explicit generated/admitted states and unique outputs over constructed
scalars, without importing source admission or a complex interpretation.
The original point-group/J/K inputs remain. Two different inverse functions
both satisfy the complete conditional native sentence: this records a missing
field constraint in that sentence, not nonuniqueness of the intended complex
geometry. The zero-labelled inverse is not asserted to be a field inverse.
-/
namespace Concise.NativeJointConstructedModels
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
open NativeJointOperatorScalarsQuotient NativeJointOperatorReflectionQuotient
open NativeJointConstructedGeometry NativeJointConstructedKernelBases
open NativeJointGenericSentence NativeJointTypedMeaning
universe u
variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G) (K : Reflection G J)
variable (inverse : Scalar G J → Scalar G J)

/-- The numeral implementation in the ring adapter has a proved unit value. -/
theorem operations_agree : NativeScalarReflectionMeaning.operatorOps G J K inverse =
    operations G J K inverse :=
  congrArg (fun o => ScalarOps.mk (zero G J) o (neg G J) (add G J) (mul G J)
    inverse (star G J K)) (zero_add G J (one G J))

theorem constructed_sentence (Index : Type) : Sentence (operations G J K inverse) Index := by
  rw [← operations_agree]
  exact NativeScalarJointMeaning.joint_sentence G J K inverse Index

def state (compact : Bool) (Index : Type) : State (Scalar := Scalar G J) (Index := Index) :=
  (kernel (operations G J K inverse) compact,
    (one G J, (firstAxis G J, fun _ _ => zero G J)))

theorem state_generated (compact : Bool) (Index : Type) :
    Generated (operations G J K inverse) compact (state G J K inverse compact Index) :=
  fun _ => ⟨[], rfl⟩

theorem state_admitted (compact : Bool) (Index : Type) :
    Admitted (operations G J K inverse) compact (state G J K inverse compact Index) := by
  refine ⟨rfl, ?_, ?_⟩
  · change mul G J (star G J K (one G J)) (one G J) = one G J
    rw [star_one, one_mul]
  · exact firstAxis_unit G J K

/-- Actual output existence and uniqueness for the explicitly constructed
state; an admission proof is produced above instead of supplied as an input. -/
theorem constructed_unique_output (compact : Bool) (Index : Type) :
    ∃ y, Relation (operations G J K inverse) compact (state G J K inverse compact Index) y ∧
      ∀ z, Relation (operations G J K inverse) compact (state G J K inverse compact Index) z → z = y :=
  constructed_sentence G J K inverse Index ⟨compact⟩ (state G J K inverse compact Index)
    ⟨state_generated G J K inverse compact Index, state_admitted G J K inverse compact Index⟩

theorem state_direction_nonzero (compact : Bool) (Index : Type)
    (w : Point) (hw : w ≠ G.zero) :
    (state G J K inverse compact Index).2.2.1 ≠ origin G J :=
  fun h => zero_ne_one G J w hw (congrArg Prod.fst h).symm

theorem kernel_at_origin :
    kernel (Index := Unit) (operations G J K inverse) false (origin G J) (origin G J) =
      inverse (one G J) := by
  rw [native_hyperbolic_kernel, hyperbolic_base]
  simp only [overlap, origin, star_zero, zero_mul, zero_add, scalar_neg_zero,
    add_zero, cube, one_mul]

def inverseIdentity (a : Scalar G J) : Scalar G J := a
def inverseZero (_ : Scalar G J) : Scalar G J := zero G J

theorem distinct_kernel_models (w : Point) (hw : w ≠ G.zero) :
    kernel (Index := Unit) (operations G J K (inverseIdentity G J)) false (origin G J) (origin G J) ≠
      kernel (Index := Unit) (operations G J K (inverseZero G J)) false (origin G J) (origin G J) := by
  rw [kernel_at_origin, kernel_at_origin]
  exact fun h => zero_ne_one G J w hw h.symm

/-- The encoded full conditional sentence alone does not determine the
inverse operation or even the hyperbolic kernel's value at the origin. -/
theorem conditional_sentence_leaves_inverse_open (w : Point) (hw : w ≠ G.zero) (Index : Type) :
    Sentence (operations G J K (inverseIdentity G J)) Index ∧
    Sentence (operations G J K (inverseZero G J)) Index ∧
    kernel (Index := Unit) (operations G J K (inverseIdentity G J)) false (origin G J) (origin G J) ≠
      kernel (Index := Unit) (operations G J K (inverseZero G J)) false (origin G J) (origin G J) :=
  ⟨constructed_sentence G J K (inverseIdentity G J) Index,
    constructed_sentence G J K (inverseZero G J) Index, distinct_kernel_models G J K w hw⟩

end Concise.NativeJointConstructedModels
