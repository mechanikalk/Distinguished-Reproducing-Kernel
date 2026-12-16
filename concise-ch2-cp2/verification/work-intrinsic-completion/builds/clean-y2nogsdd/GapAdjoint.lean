import GapCells

/- The adjoint recovered from incidence is conjugation in the field plane. -/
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

theorem model_adjoint (a : F) : Adjoint Q pe pf (a,𝟘) (a†,𝟘) := by
  have p := (model_tests F).1.geometry.spine
  apply (adjoint_iff p (model_axis a) (model_axis a†)).mpr
  intro t v m
  obtain ⟨b,rfl⟩ := (model_axis_iff t).mp (product_axes m).1
  obtain rfl := (model_times_iff b a v).mp m
  have eq : h (a†,𝟘) (b,𝟘) = h pe (b*a,𝟘) := by fring [h,pe]
  exact ⟨fun z => eq.symm.trans z,fun z => eq.trans z⟩

theorem model_adjoint_iff (a : F) (z : Pt F) :
    Adjoint Q pe pf (a,𝟘) z ↔ z=(a†,𝟘) :=
  ⟨fun g => adjoint_unique (model_tests F).1.geometry.spine g (model_adjoint a),
    fun eq => eq.symm ▸ model_adjoint a⟩

theorem model_norm_iff (a : F) :
    SquareValue Q pe pf (a,𝟘) ↔ ∃ b : F, b*b†=a := by
  constructor
  · rintro ⟨x,u,adj,t⟩
    obtain ⟨b,rfl⟩ := (model_axis_iff x).mp adj.radial
    obtain rfl := (model_adjoint_iff b u).mp adj
    exact ⟨b,congrArg Prod.fst ((model_times_iff b b† _).mp t).symm⟩
  rintro ⟨b,rfl⟩
  exact ⟨_,_,model_adjoint b,model_times b b†⟩

theorem model_sign_iff (a : F) :
    NormSign Q pe pf (a,𝟘) ↔ (∃ b : F, b*b†=a) ∨ (∃ b : F, b*b†= -a) := by
  apply or_congr (model_norm_iff a)
  constructor
  · rintro ⟨y,⟨o,orig,add⟩,sq⟩
    obtain ⟨b,rfl⟩ := (model_axis_iff y).mp
      (norm_square_fixed (model_tests F).1.geometry.spine sq).1
    have z : a+b=𝟘 := congrArg Prod.fst
      (((model_plus_iff a b o).mp add).symm.trans (origin_iff'.mp orig))
    exact neg_unique z ▸ (model_norm_iff b).mp sq
  intro g
  exact ⟨(-a,𝟘),⟨po,origin_iff'.mpr rfl,(model_plus_iff a (-a) _).mpr
    (pair_eq (addN a).symm rfl)⟩,(model_norm_iff (-a)).mpr g⟩

#print axioms model_adjoint
#print axioms model_adjoint_iff
#print axioms model_norm_iff
#print axioms model_sign_iff
end Concise.FieldModel
