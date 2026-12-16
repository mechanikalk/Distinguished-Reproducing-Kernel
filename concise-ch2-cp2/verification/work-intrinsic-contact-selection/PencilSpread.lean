import PencilRule

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {A : (Pt F → F) → F} {B : (P3 F → F) → F}

/-- On a chart that reproduces, the squared norm test is equivalent to
    angular reproduction and retention of the marked spread diagonal. -/
theorem pencil_spread (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) (t : F → F)
    (read : ∀ z, z*z† = 𝟙 → RowSpread Q pe pf po pe (z*z,𝟘) (t z,𝟘)) :
    slice A (fun z => across z*(across z)†) = 𝟘 ↔
    Angular (slice A) ∧
      NormBelow Q pe pf (slice A t,𝟘) (slice A (fun z => t z*t z),𝟘) := by
  constructor
  · intro ret
    have ang := (pencil_angular pos law ret).1
    exact ⟨ang,(no_decrease_iff (weighted_chart pos) sliceRatio ang t read).mpr
      ((pencil_rule pos law).mp ret)⟩
  rintro ⟨ang,up⟩
  exact (pencil_rule pos law).mpr
    ((no_decrease_iff (weighted_chart pos) sliceRatio ang t read).mp up)

#print axioms pencil_spread
end Concise.FieldModel.AngularRead
