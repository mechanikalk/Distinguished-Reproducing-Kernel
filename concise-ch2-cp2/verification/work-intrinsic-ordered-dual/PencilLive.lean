import PencilLift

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

theorem weighted_chart (pos : Design.Positive A) :
    Design.Positive (fun f => two*six*A (fun v => sliceWeight v*(sliceWeight v)†*f v)) := by
  obtain ⟨s,hs⟩ := Fld.pyth (two : F) two
  change s*s† = two*two† + two*two† at hs
  obtain ⟨t,ht⟩ := Fld.pyth s two
  change t*t† = s*s† + two*two† at ht
  have e : t*t† = two*six := by rw [ht,hs]; xring [two,six,three]
  rw [←e]
  intro P pt add sc
  apply sc t
  exact pos (fun C => P (fun f => C (fun v => sliceWeight v*(sliceWeight v)†*f v)))
    (fun x => sc (sliceWeight x) _ (pt x)) (fun _ _ l r => add _ _ l r)
    (fun c _ m => sc c _ m)

/-- No angular rule or unit circle is assumed of the support. -/
theorem slice_live (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) :
    ∃ S M, Sampled S M ∧ (∀ f, M f = slice A f) ∧
      ∀ g : F → F, M (fun z => g z*(g z)†) = 𝟘 → ∀ z, S z → g z = 𝟘 := by
  rcases live_support (weighted_chart pos) sliceRatio with zero|⟨S,M,p,e,t⟩
  · exact (mul_ne two_ne two_ne ((slice_moments pos law).1.symm.trans (zero (fun _ => 𝟙)))).elim
  refine ⟨S,M,p,e,?_⟩
  intro g norm
  obtain ⟨a,v,k⟩ := t g
  apply k
  have eq : a*a† + 𝟘*(𝟘 : F)† = 𝟘 := by rw [zero_mul,add0,←v,norm]
  exact (Fld.aniso a 𝟘 eq).1

#print axioms weighted_chart
#print axioms slice_live
end Concise.FieldModel.AngularRead
