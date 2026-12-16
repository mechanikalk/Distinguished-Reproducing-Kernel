import SignedFieldSquares
import SignedFrameInput
import PositiveReal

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
variable {x y k : Pt F} {H G : Pt F → Pt F → Prop}

open Concise.ContactInput (edgeReturn)

/-- Trivial conjugation makes every paired scalar self-adjoint.
    The separating pair therefore fails at every proposed mark. -/
theorem hs_model_stable (fixed : ∀ a : F, a† = a)
    (p : sc_pair ClaudeModel.Q H G) (xi : H x y) {j : Pt F} (jx : G j x) :
    SameRow ClaudeModel.Q y j := by
  obtain ⟨c,m⟩ := hs_model_scalar p
  have sym : ∀ x y : Pt F, ClaudeModel.Q x y → ClaudeModel.Q y x := fun _ _ => Q_symm
  intro z
  obtain ⟨u,zu⟩ := p.1.1 z
  have read : h y z = h x u :=
    (congrArg (fun v => h v z) (m _ _ xi)).trans ((h_sm_left c x z).trans
      ((congrArg (fun a => a * h x z) (fixed c)).symm.trans
        ((h_sm_right c x z).symm.trans (congrArg (h x) (m _ _ zu)).symm)))
  have eq : ClaudeModel.Q y z ↔ ClaudeModel.Q x u :=
    ⟨fun q => read.symm.trans q,fun q => read.trans q⟩
  exact eq.trans ((sc_swap sym p).2.2 jx zu).symm

theorem hs_model_no_return (fixed : ∀ a : F, a† = a) :
    ¬ edgeReturn (ClaudeModel.Q : Pt F → Pt F → Prop) := by
  intro h
  obtain ⟨_,_,_,_,_,_,w⟩ := rw_literal.mp (ce_rows.mp h)
  obtain ⟨_,_,_,p,ei,je,sep⟩ := w.2.2.2.2.2.2.2.1
  exact sep (hs_model_stable fixed (am_exact w p) ei je)

/-- The constructed ordered line in the earlier development supplies
    a concrete example. Keeping the frame alone loses a restriction
    that even changing all marks cannot restore. -/
theorem hs_real_frame_gap :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (R N : X → X → Prop),
      hs_frame_base Q e o f R N ∧ ¬ hs_axis_closure Q e ∧ ¬ edgeReturn Q ∧
      ¬ ∃ i K L, rax_solution Q i K L := by
  obtain ⟨R,N,base⟩ := hs_model_base FieldModel.Euclid.Line
  have bad := hs_model_no_return FieldModel.Euclid.stable
  refine ⟨_,_,_,_,_,R,N,base,fun closed => bad (hs_frame_iff.mpr ⟨_,_,_,R,N,base,closed⟩),
    bad,?_⟩
  exact fun sol => bad (ce_rows.mpr (rax_input.mpr sol))

#print axioms hs_model_stable
#print axioms hs_model_no_return
#print axioms hs_real_frame_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
