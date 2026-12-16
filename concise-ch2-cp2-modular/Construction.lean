import Witness

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

/-- The constructed complexification provides a frame and a closed scalar
    axis. Obtain a solution directly from these two facts. No geometric
    report or prior existence of the recorded statement is required. -/
theorem hs_separated_entry :
    ∃ (Y : Type) (R : Y → Y → Prop) (i : Y) (U V : Y → Y → Y → Prop),
      rax_solution R i U V ∧ (∀ x y, SameRow R x y → x=y) := by
  obtain ⟨R,N,base⟩ := hs_model_base FieldModel.Euclid.Complex
  obtain ⟨U,V,s⟩ := hs_frame_support.mp
    ⟨ClaudeModel.po,ClaudeModel.pf,R,N,base,hs_constructed_closure⟩
  exact ⟨ClaudeModel.Pt FieldModel.Euclid.Complex,ClaudeModel.Q,ClaudeModel.pe,
    U,V,s,fun _ _ row => ClaudeModel.row_inj row⟩

theorem hs_direct_entry :
    ∃ (Y : Type) (R : Y → Y → Prop) (i : Y) (U V : Y → Y → Y → Prop),
      rax_solution R i U V ∧ DistinctAxis R i := by
  obtain ⟨Y,R,i,U,V,s,sep⟩ := hs_separated_entry
  exact ⟨Y,R,i,U,V,s,fun {_ _} _ row => sep _ _ row⟩

/-- Return to the original sentence before importing either extension. -/
theorem hs_direct_datum :
    ∃ (Y : Type) (R : Y → Y → Prop), Concise.ContactInput.datum R := by
  obtain ⟨Y,R,i,U,V,s,pin⟩ := hs_direct_entry
  exact ⟨Y,R,hs_exact_criterion.mpr ⟨i,U,V,s,pin⟩⟩

#print axioms hs_direct_entry
#print axioms hs_direct_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
