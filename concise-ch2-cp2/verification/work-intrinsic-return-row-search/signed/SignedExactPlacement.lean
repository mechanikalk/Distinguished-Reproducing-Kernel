import SignedExactIntrinsic
import SignedAltRectangle

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidencePlane (Origin Radial)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}

/-- Compare two kernels with no named unit parameter. The old
    intersection names the unit. Of the six placements only the
    first two at equal targets are needed to transport alignment. -/
theorem hs_exact_placement (F G : X → X → X) (o c : X)
    (left : ∀ y, F o y = F o o) (right : ∀ x, F x o = F o o)
    (many : ¬ ∀ t, t = F o o) (next : G o o = F o o)
    (agree : ∀ i j z, hs_rescale (Links (fun x y t => F x y = t)) (F o o) o c
      (fun x y t => F x y = t) i j z ↔ G i j = z)
    (joint : hs_rectangle (Links (fun x y t => F x y = t)) (F o o)) :
    let Q := Links (fun x y t => F x y = t)
    c = F o o ∧ (∀ i j, G i j = F i j) ∧
      Origin Q o ∧ (¬ Origin Q (F o o)) ∧ (¬ ∀ t, Aligned Q (F o o) t) := by
  intro Q
  obtain ⟨ce,same,zero,live,off⟩ := hs_exact_directions F G left right many next agree
  refine ⟨ce,same,zero,live,hs_exact_access off ?_⟩
  intro a ea
  rcases joint a a ea ea with blank|blank|⟨u,_,_,_,_,first,second,_⟩
  · exact .inl blank
  · exact .inl blank
  obtain ⟨H,J,p,eu,_⟩ := first
  obtain ⟨U,V,q,ua,_⟩ := second
  exact .inr ⟨u,H,J,U,V,p,eu,q,ua⟩

#print axioms hs_exact_placement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
