import EscapeNarrow
import EscapeSpeed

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

theorem apart_step (C : Ground → Prop)
    (transfer : ∀ {x}, IsSquare x → C x)
    (opposed : ∀ {x y}, C x → C y → x+y = 𝟘 → x = 𝟘) (x u c y : Ground) (d : Nat)
    (test : (C (c*x + -y + -(𝟙+𝟙)) ∧ d=0) ∨ (¬ C (c*x + -y + -(𝟙+𝟙)) ∧ d=3))
    (window : Interval (c * u + -(y + num d)))
    (low : IsSquare (𝟙 + c * (x + -u)) ∧ 𝟙 + c * (x + -u) ≠ 𝟘)
    (high : IsSquare (𝟙 + -(c * (x + -u))) ∧ 𝟙 + -(c * (x + -u)) ≠ 𝟘) : False := by
  rcases test with ⟨h,rfl⟩|⟨h,rfl⟩
  · rw [show num 0 = 𝟘 from rfl] at window
    obtain ⟨s,nz⟩ := strict_add high (interval_complement window)
    apply nz
    refine opposed (transfer s) h ?_
    fring
  rw [show num 3 = 𝟙+𝟙+𝟙 by
    change num 1+𝟙+𝟙 = _
    rw [cast_one]] at window
  apply h
  apply transfer
  have t := sq_add low.1 (interval_sq window)
  rw [show 𝟙 + c * (x + -u) + (c*u + -(y+(𝟙+𝟙+𝟙))) = c*x + -y + -(𝟙+𝟙) by fring] at t
  exact t

#print axioms apart_step
end Escape
end Concise.FieldModel
