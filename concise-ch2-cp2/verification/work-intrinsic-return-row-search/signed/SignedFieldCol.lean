import SignedColReport
import SignedFieldInterchange

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

open Concise.ClaudeModel Concise.ClaudeModel.Fld
variable {F : Type} [Fld F]

/-- The whole comparison class passes the triple movement test.
    Its proof uses ordinary access, without extracting any roots. -/
theorem hs_field_col (F : Type) [Fld F] :
    let Q := (ClaudeModel.Q : Pt F → Pt F → Prop)
    (∃ R, hs_shift_plane Q pe po pf R) ∧
    (∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) := by
  intro Q
  obtain ⟨R,N,sym,zero,_,rot,fe,slide,oe,cover,turn⟩ := hs_model_base F
  have off : ¬ Aligned Q pe pf := by
    intro al
    obtain ⟨a,eq⟩ := (FieldModel.model_axis_iff _).mp (hs_model_radial al)
    exact Fld.one_ne_zero (F := F) (congrArg Prod.snd eq)
  have plane : hs_shift_plane Q pe po pf R :=
    ⟨sym,zero,rot,fe,off,cover,turn,fun al => hs_field_access al⟩
  have weak := hs_local_forget plane
  have hom := hs_col_transitive weak (hs_col_flat weak slide.toParallel) zero oe
    (hs_shift_marks weak).1
  exact ⟨⟨R,plane⟩,(hs_col_collective weak).mpr ((hs_col_free weak).mpr hom)⟩

/-- The extension has a skew imaginary unit and all the unmarked
    movement. The failure of the shared column remains visible on
    every live axis, even after changing the reference points. -/
theorem hs_field_col_missing :
    let X := Pt FieldModel.Extension
    let Q := (ClaudeModel.Q : X → X → Prop)
    (∃ i : FieldModel.Extension, i*i = -𝟙 ∧ i† = -i ∧ i† ≠ i) ∧
    (∃ R, hs_shift_plane Q pe po pf R) ∧
    (∀ x, ∃ G y z, hs_col_action Q G ∧ G x y ∧ ¬ hs_col Q x y z) ∧
    (∀ k, ¬ Origin Q k → ¬ hs_interchange Q k) ∧ ¬ ∃ i K L, rax_solution Q i K L := by
  intro X Q
  obtain ⟨skew,_,_,_,fail⟩ := hs_complex_frame_gap
  obtain ⟨⟨R,plane⟩,move⟩ := hs_field_col FieldModel.Extension
  exact ⟨skew,⟨R,plane⟩,move,fun k nk test => fail (hs_col_joint.mp
    ⟨⟨pe,po,pf,R,plane⟩,move,k,nk,test⟩),fail⟩

#print axioms hs_field_col
#print axioms hs_field_col_missing
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
