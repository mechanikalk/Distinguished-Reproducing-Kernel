import SignedFrameShift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- A contact on a line stays on a line when the two arguments
    move under different legs of a reversible pair. -/
theorem hs_ray_pair (h : sc_pair Q H G) (xu : H x u)
    (al : Aligned Q x y) (hit : Q x y) : ∃ v, Aligned Q u v ∧ Q u v := by
  obtain ⟨v,yv⟩ := h.2.1.1 y
  have uy := total_aligned_flip ((h.1.2.2 xu y).mp (total_aligned_flip al))
  exact ⟨v,(h.2.1.2.2 yv u).mp uy,(h.2.2 xu yv).mp hit⟩

theorem hs_ray_bridge (g : Bridge Q Q R) (xu : R x u)
    (al : Aligned Q x y) (hit : Q x y) : ∃ v, Aligned Q u v ∧ Q u v := by
  obtain ⟨v,yv⟩ := g.left y
  exact ⟨v,(ir_aligned g xu yv).mp al,(g.edge xu yv).mp hit⟩

#print axioms hs_ray_pair
#print axioms hs_ray_bridge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
