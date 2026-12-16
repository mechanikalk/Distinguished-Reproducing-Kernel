import GapTransport
import GapAdjoint
import GapTwin

/- A fourth root is forced in the ground field by seeing either end
   of a particular fixed contact in the complexified plane. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {F : Type} [Fld F]

theorem field_root_two (real : ∀ a : F, a†=a) :
    ∃ t : F, t*t=𝟙+𝟙 := by
  obtain ⟨t,g⟩ := Fld.pyth (𝟙:F) 𝟙
  rw [real,real,Fld.mul_one] at g
  exact ⟨t,g⟩

theorem norm_fourth (real : ∀ a : F, a†=a) {t : F} (sq : t*t=𝟙+𝟙)
    (b : Cplx F) (norm : Cplx.norm b = t) : ∃ y : F, (y*y)*(y*y)=𝟙+𝟙 := by
  obtain ⟨y,h⟩ := Cplx.norm_as_square real b
  exact ⟨y,by rw [h,norm,sq]⟩

theorem sign_fourth (real : ∀ a : F, a†=a) {t : F} (sq : t*t=𝟙+𝟙) :
    letI := Cplx.field real
    NormSign Q pe pf (Cplx.ofReal t,𝟘) → ∃ y : F, (y*y)*(y*y)=𝟙+𝟙 := by
  letI := Cplx.field real
  intro h
  rcases (model_sign_iff (Cplx.ofReal t)).mp h with ⟨z,u⟩|⟨z,u⟩
  · exact norm_fourth real sq z (congrArg Cplx.re ((Cplx.norm_eq z).symm.trans u))
  exact norm_fourth real (tm_nn sq) z (congrArg Cplx.re ((Cplx.norm_eq z).symm.trans u))

theorem contact_fourth (real : ∀ a : F, a†=a) :
    letI := Cplx.field real
    ∀ P : Pt (Cplx F) → Pt (Cplx F) → Prop, Equivalent Q P →
    ∃ t : F, t*t=𝟙+𝟙 ∧
      let x : Pt (Cplx F) := (Cplx.ofReal t,𝟘)
      ∃ k, Adjoint P pe pf x x ∧ Adjoint P pe pf k k ∧ P x k ∧
        ((Realized P pe x ∨ Realized P pe k) → ∃ y : F, (y*y)*(y*y)=𝟙+𝟙) := by
  letI := Cplx.field real
  intro P eq
  have d := model_tests (Cplx F)
  have dp := move_tests d eq
  have twin := gap_twin d eq (model_twin (Cplx F))
  have m := twin_mobile dp twin
  obtain ⟨t,sq⟩ := field_root_two real
  let a := Cplx.ofReal t
  have star : a†=a := Cplx.ext rfl neg_zero
  have double : a*a = 𝟙+𝟙 := by
    change Cplx.times (Cplx.ofReal t) (Cplx.ofReal t) =
      Cplx.plus (Cplx.ofReal 𝟙) (Cplx.ofReal 𝟙)
    apply Cplx.ext
    · change t*t + -((𝟘:F)*𝟘) = 𝟙+𝟙
      rw [mul_zero,neg_zero,add0,sq]
    change t*𝟘+𝟘*t=(𝟘:F)+𝟘
    rw [mul_zero,zero_mul]
  have ax := (gap_adjoint d eq _ _).mp
    ((model_adjoint_iff a (a,𝟘)).mpr (pair_eq star.symm rfl))
  have xx := (gap_times d eq _ _ _).mp (model_times a a)
  have add : Plus P pe pf pe pe (a*a,𝟘) :=
    (gap_plus d eq _ _ _).mp ((model_plus_iff 𝟙 𝟙 _).mpr (pair_eq double rfl))
  have pr := pos_add m (pos_unit m) (pos_unit m) add
  obtain ⟨k,ak,edge,h⟩ := sign_contact dp twin ax xx pr
  exact ⟨t,sq,k,ax,ak,edge,fun seen =>
    sign_fourth real sq ((gap_sign d eq _).mpr (h seen))⟩

theorem fixed_fourth (real : ∀ a : F, a†=a) :
    letI := Cplx.field real
    ∀ P : Pt (Cplx F) → Pt (Cplx F) → Prop, Equivalent Q P →
    FixedCoverage P pe pf → ∃ y : F, (y*y)*(y*y)=𝟙+𝟙 := by
  letI := Cplx.field real
  intro P eq cover
  obtain ⟨_,_,_,ax,ak,edge,h⟩ := contact_fourth real P eq
  exact h (cover _ _ ax ak edge)

#print axioms field_root_two
#print axioms norm_fourth
#print axioms sign_fourth
#print axioms contact_fourth
#print axioms fixed_fourth
end Concise.FieldModel
