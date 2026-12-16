import AxisEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
namespace Escape

variable {P : Pt Extension → Pt Extension → Prop}

/- Each sample lies on the real ray. Projecting the whole printer
   keeps these samples while removing the phase from its alphabet. -/
theorem real_printer (eq : Equivalent Q P) (v : Nat → Ground) :
    ∃ U, Flow.Printed P pe pe U ∧ Flow.FastGraph P pe U ∧
      ∀ n, U (realPt (num n)) (realPt (sample (chooseDigit v) n)) := by
  obtain ⟨U,⟨_,gi,pr,speed,_⟩,samples,_⟩ := escape_listing eq v
  have d := move_tests (model_tests Extension) eq
  have h := d.1.geometry
  have ab : Abelian P pe pf := dilation_order h.spine h.anchor d.2
  have g : RowGraph P pe pf po (RowQuadrance P pe pf po) := .inl fun _ _ _ => Iff.rfl
  refine ⟨_,ContactsTest.printed_real h ab g gi pr,
    ContactsTest.projected_fast h ab g gi pr speed,fun n => ?_⟩
  exact ⟨_,samples n,(Readings.reading_self_iff h g).mpr (real_adjoint eq _)⟩

#print axioms real_printer
end Escape
end Concise.FieldModel
