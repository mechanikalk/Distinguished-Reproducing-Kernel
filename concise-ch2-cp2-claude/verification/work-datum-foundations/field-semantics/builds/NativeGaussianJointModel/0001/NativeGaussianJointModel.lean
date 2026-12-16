import NativeGaussianJointMeaning
import NativeDatumPointGeometry

/-! An inhabited, fully concrete model of the unchanged conditional native
specification. Admission, non-nullity, G/J/K, anisotropy and field operations
are proved for these states. This is not uniqueness of the scalar carrier. -/
namespace Concise.NativeGaussianJointModel
open NativeGaussianRational NativeDatumPointGeometry NativeJointGenericSentence

theorem operations_agree : NativeGaussianReflectionMeaning.operatorOps inv = scalarOps := rfl

theorem full_sentence (Index : Type) : Sentence scalarOps Index := by
  rw [← operations_agree]
  exact NativeGaussianJointMeaning.field_joint_sentence Index

def state (face : Bool) (Index : Type) : State (Scalar := Scalar) (Index := Index) :=
  (kernel scalarOps face, (one,(firstAxis,fun _ _ => zero)))

theorem state_generated (face : Bool) (Index : Type) :
    Generated scalarOps face (state face Index) := fun _ => ⟨[],rfl⟩

theorem state_admitted (face : Bool) (Index : Type) :
    Admitted scalarOps face (state face Index) := by
  refine ⟨rfl,one_phase_unit,firstAxis_unit⟩

theorem state_nonnull (face : Bool) (Index : Type) :
    (state face Index).2.2.1 ≠ origin := nontrivial_point

/-- Both signs have an explicit generated/admitted non-null input. -/
theorem unique_output (face : Bool) (Index : Type) :
    ∃ y, Relation scalarOps face (state face Index) y ∧
      ∀ z, Relation scalarOps face (state face Index) z → z = y :=
  full_sentence Index ⟨face⟩ (state face Index)
    ⟨state_generated face Index,state_admitted face Index⟩

def overlap (x y : NativeDatumPointGeometry.Point) : Scalar :=
  add (mul x.1 (star y.1)) (mul x.2 (star y.2))

def hyperbolicBase (x y : NativeDatumPointGeometry.Point) : Scalar :=
  add one (neg (overlap x y))

def cube (a : Scalar) : Scalar := mul (mul a a) a

theorem hyperbolic_kernel_formula (x y : NativeDatumPointGeometry.Point) :
    kernel (Index := Unit) scalarOps false x y = inv (cube (hyperbolicBase x y)) := rfl

theorem cube_nonzero {a : Scalar} (h : a ≠ zero) : cube a ≠ zero := by
  intro hz
  have hh := (mul_eq_zero_iff (mul a a) a).mp hz
  exact hh.elim (fun h' => ((mul_eq_zero_iff a a).mp h').elim h h) h

/-- Genuine kernel reciprocal identity. A chart denominator must be nonzero;
the inverse law itself is a proved conclusion of the concrete field. -/
theorem hyperbolic_kernel_cancels (x y : NativeDatumPointGeometry.Point)
    (h : hyperbolicBase x y ≠ zero) :
    mul (cube (hyperbolicBase x y)) (kernel (Index := Unit) scalarOps false x y) = one :=
  mul_inv_cancel (cube_nonzero h)

theorem kernel_at_origin (face : Bool) :
    kernel (Index := Unit) scalarOps face origin origin = one := by
  cases face <;>
    simp only [kernel,scalarOps,origin,star_zero,zero_mul,add_zero,neg_zero,
      one_mul,inv_one,Bool.false_eq_true,if_false,if_true]

end Concise.NativeGaussianJointModel
