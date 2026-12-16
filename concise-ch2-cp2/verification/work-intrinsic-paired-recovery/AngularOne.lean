import AngularRetain
import AngularProbesForward
import AngularSupport
import AngularUnit
import AngularDefect

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {A : (Pt F → F) → F}

/-- No unit condition on U or the sampling points. Positivity and
    cubic angular reproduction force unit norm on every live reading. -/
theorem unit_support (pos : Design.Positive A) (U : Pt F → F)
    (h : Angular (fun f => A (fun v => f (U v)))) :
    ∃ S M, Sampled S M ∧ Angular M ∧ (∀ f, M f = A (fun v => f (U v))) ∧
      (∀ z, S z → z*z† = 𝟙) ∧
      ∀ g : F → F, M (fun z => g z*(g z)†) = 𝟘 → ∀ z, S z → g z = 𝟘 := by
  obtain ⟨S,M,p,ang,e,live⟩ := positive_sample pos U h
  refine ⟨S,M,p,ang,e,?_,live⟩
  exact fun z sz => sub_eq (live (fun t => t*t† + -𝟙) (unit_error p ang) z sz)

/-- A single diagonal suffices with positive weights. It forces the
    reference to occur on the support, even when that was not specified. -/
theorem one_diagonal (pos : Design.Positive A) (U : Pt F → F)
    (h : Angular (fun f => A (fun v => f (U v)))) (ux : x*x† = 𝟙)
    (diag : A (fun v => projectionSquare x (U v) * projectionSquare (U v) x) =
      projectionSquare x x * A (fun v => projectionSquare x (U v))) :
    ∃ S M, Sampled S M ∧ Angular M ∧ (∀ f, M f = A (fun v => f (U v))) ∧
      (∀ z, S z → z*z† = 𝟙) ∧ S x ∧
      (∀ z, S z ↔ (z*z)*(z*z) = (x*x)*(x*x)) ∧
      (∃ a b c d, ∀ z, S z → z† = a + b*z + c*(z*z) + d*cu z) := by
  obtain ⟨S,M,p,ang,e,u,live⟩ := unit_support pos U h
  have eq : M (fun z => projectionSquare x z * projectionSquare z x) =
      projectionSquare x x * M (fun z => projectionSquare x z) := by
    rw [e,e]
    exact diag
  have common : ∀ z, S z → (z*z)*(z*z) = (x*x)*(x*x) :=
    fun z sz => sub_eq (live (fun t => (t*t)*(t*t) + -((x*x)*(x*x)))
      (projection_defect p u ux eq) z sz)
  have all := full p ang u common
  exact ⟨S,M,p,ang,e,u,(all x).mpr rfl,all,interpolate p ang u common (fun z => z†)⟩

/-- All scalar observations of a selected angular sample have their
    original weights determined, including those outside the initial cubic tests. -/
theorem whole_average (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙)
    (sx : S x) (sy : S y) (diff : y*y = -(x*x))
    (common : ∀ z, S z → (z*z)*(z*z) = (x*x)*(x*x)) (g : F → F) :
    L g = g x + g (-x) + g y + g (-y) := by
  obtain ⟨a,b,c,d,e⟩ := interpolate p h u common g
  obtain ⟨con,m,n,o⟩ := moments p h
  have pair (z : F) (sz : S z) : g z + g (-z) = two*a + two*c*(z*z) := by
    have opp := (full p h u common (-z)).mpr
      (Eq.trans (show (-z*(-z))*(-z*(-z)) = (z*z)*(z*z) by xring) (common z sz))
    rw [e z sz,e (-z) opp]
    xring [two,cu]
  refine (agree p g (fun z => a+b*z+c*(z*z)+d*cu z) e).trans ?_
  rw [plus p,plus p,plus p,scale p,scale p,scale p,con,m,n,o,addA (g x + g (-x)),pair x sx,pair y sy,diff]
  xring [four,two]

#print axioms unit_support
#print axioms one_diagonal
#print axioms whole_average
end Concise.FieldModel.AngularRead
