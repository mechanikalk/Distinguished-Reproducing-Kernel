import SignedFieldCol
import SignedPencilPaths

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin)
open Concise.ClaudeModel

/-- On the quadratic extension, reversing the order of two paired
    movements gives the very same point at both reference names.
    The shared column requirement for all live targets still fails. -/
theorem hs_exact_square_gap :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ ¬ Origin Q e ∧
      (∃ x y, Aligned Q x y ∧ Q x y) ∧
      (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
      (∃ G, hs_col_action Q G ∧ G o e) ∧ (∃ b, ¬ Aligned Q e b) ∧
      (∀ H J A B, pmv_pair Q H J → pmv_pair Q A B →
        ∀ x u y v z, (x=e ∨ x=o) → H x u → A u y → A x v → H v z → z=y) ∧
      ¬ hs_interchange Q e ∧ ¬ Concise.ContactInput.datum Q := by
  obtain ⟨_,⟨R,s⟩,_,miss,fail⟩ := hs_field_col_missing
  have plane := hs_local_forget s
  have ne := (hs_shift_marks plane).1
  obtain ⟨a,ea,hit⟩ := hs_col_axis plane ne
  obtain ⟨T,N,base⟩ := hs_model_base FieldModel.Extension
  have outside := (hs_orbit_outside base).2
  obtain ⟨sym,zero,_,rot,fe,slide,oe,_,turn⟩ := base
  refine ⟨Pt FieldModel.Extension,ClaudeModel.Q,pe,po,sym,zero,ne,⟨pe,a,ea,hit⟩,turn,
    ⟨N,hs_col_flat plane slide.toParallel,oe⟩,⟨pf,plane.2.2.2.2.1⟩,?_,miss _ ne,?_⟩
  · intro H J A B h m x u y v z _ xu uy xv vz
    have p := rw_motion_reflect sym hs_field_access outside h
    have q := rw_motion_reflect sym hs_field_access outside m
    exact (row_inj (hs_pencil_commute sym rot fe zero slide oe hs_field_access outside
      p q xu uy xv vz)).symm
  intro h
  obtain ⟨i,b,M,j,D,frame⟩ := ls_input.mpr h
  obtain ⟨_,P,w⟩ := rw_fixed.mp frame
  exact fail (rax_input.mp (rw_literal.mpr ⟨i,b,j,M,D,P,w⟩))

#print axioms hs_exact_square_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
