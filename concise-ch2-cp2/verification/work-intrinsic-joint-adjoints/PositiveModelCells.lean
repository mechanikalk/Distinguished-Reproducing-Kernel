import PositiveBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PositiveModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Plus Times)
open Probes (Entries)
open Positive

variable {F : Type} [Fld F]
variable {L M : Pt F → Pt F → Pt F → Prop} {A B : (Pt F → F) → F}
local notation "Kt" => (Entries (compactPoint (F:=F)))

theorem positive_model_times (a b : F) (t : Pt F) :
    Times (Links Kt) pe pf (a,𝟘) (b,𝟘) t ↔ (a*b,𝟘) = t :=
  (gap_times (model_tests F) (ReflectionExamples.model_frame F).2 _ _ _).symm.trans
    ((model_times_iff a b t).trans ⟨Eq.symm,Eq.symm⟩)

theorem positive_model_plus (a b : F) (t : Pt F) :
    Plus (Links Kt) pe pf (a,𝟘) (b,𝟘) t ↔ (a+b,𝟘) = t :=
  (gap_plus (model_tests F) (ReflectionExamples.model_frame F).2 _ _ _).symm.trans
    ((model_plus_iff a b t).trans ⟨Eq.symm,Eq.symm⟩)

theorem positive_model_square (w : Pt F) :
    SquareValue (Links Kt) pe pf w ↔ ∃ a : F, (a*a†,𝟘) = w := by
  have d := model_tests F
  have eq := (ReflectionExamples.model_frame F).2
  constructor
  · rintro ⟨x,y,adj,mul⟩
    have va := (gap_adjoint d eq _ _).mpr adj
    obtain ⟨a,rfl⟩ := (model_axis_iff x).mp va.radial
    obtain rfl := (model_adjoint_iff a y).mp va
    exact ⟨a,(positive_model_times a a† w).mp mul⟩
  rintro ⟨a,rfl⟩
  exact ⟨_,_,(gap_adjoint d eq _ _).mp (model_adjoint a),
    (positive_model_times a a† _).mpr rfl⟩

theorem positive_model_atom (z x y t : Pt F) :
    (∃ a b, Kt x z a ∧ Kt z y b ∧ Times (Links Kt) pe pf a b t) ↔
      ((compactPoint x z).1 * (compactPoint z y).1,𝟘) = t := by
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact (positive_model_times (compactPoint x z).1 (compactPoint z y).1 t).mp h
  intro eq
  exact ⟨_,_,rfl,rfl,(positive_model_times (compactPoint x z).1 (compactPoint z y).1 t).mpr eq⟩

theorem positive_model_add (l : ∀ x y t, L x y t ↔ (A (fun z => (compactPoint x z).1 * (compactPoint z y).1),𝟘) = t)
    (m : ∀ x y t, M x y t ↔ (B (fun z => (compactPoint x z).1 * (compactPoint z y).1),𝟘) = t) (x y t : Pt F) :
    (∃ a b, L x y a ∧ M x y b ∧ Plus (Links Kt) pe pf a b t) ↔
      (A (fun z => (compactPoint x z).1 * (compactPoint z y).1) + B (fun z => (compactPoint x z).1 * (compactPoint z y).1),𝟘) = t := by
  constructor
  · rintro ⟨_,_,ll,mm,add⟩
    obtain rfl := (l x y _).mp ll
    obtain rfl := (m x y _).mp mm
    exact (positive_model_plus _ _ _).mp add
  intro eq
  exact ⟨_,_,(l x y _).mpr rfl,(m x y _).mpr rfl,(positive_model_plus _ _ _).mpr eq⟩

theorem positive_model_scale (a : F) (l : ∀ x y t, L x y t ↔ (A (fun z => (compactPoint x z).1 * (compactPoint z y).1),𝟘) = t)
    (x y t : Pt F) :
    (∃ b, L x y b ∧ Times (Links Kt) pe pf (a*a†,𝟘) b t) ↔
      (a*a† * A (fun z => (compactPoint x z).1 * (compactPoint z y).1),𝟘) = t := by
  constructor
  · rintro ⟨_,ll,mul⟩
    obtain rfl := (l x y _).mp ll
    exact (positive_model_times _ _ _).mp mul
  intro eq
  exact ⟨_,(l x y _).mpr rfl,(positive_model_times _ _ _).mpr eq⟩

#print axioms positive_model_times
#print axioms positive_model_plus
#print axioms positive_model_square
#print axioms positive_model_atom
#print axioms positive_model_add
#print axioms positive_model_scale
end Concise.FieldModel.PositiveModel
