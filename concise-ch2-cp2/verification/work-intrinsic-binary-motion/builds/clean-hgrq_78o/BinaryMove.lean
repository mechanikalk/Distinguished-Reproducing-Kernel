import BinaryInput

set_option genInjectivity false
set_option autoImplicit false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Continuity
open Concise.NativeIncidenceDiagram.LocalBook.Profile
namespace Binary
variable {X : Type} {Q R U : X → X → Prop} {e o z : X}

theorem meeting (a : Equivalent Q R) (h : Intersects Q e U z) : Intersects R e U z := by
  intro j mj x val
  obtain ⟨d,v,⟨k,step,inv⟩,b,c⟩ := h j ((a.mark e j).mpr mj) x val
  exact ⟨d,v,⟨k,(a.plus e j e k).mp step,(a.inverse e k d).mp inv⟩,
    (Flow.ball_transfer a e x v d).mp b,(Flow.ball_transfer a e v z d).mp c⟩

theorem move (a : Equivalent Q R) (h : Complete Q e o) : Complete R e o := by
  constructor
  · intro U sc
    obtain ⟨z,m,u⟩ := h.1 U (Driven.script_along a.reverse sc)
    exact ⟨z,meeting a m,fun w b => u w (meeting a.reverse b)⟩
  intro x rx nx
  obtain ⟨U,z,sc,m,r,t⟩ := h.2 x ((a.radial e x).mpr rx) nx
  exact ⟨U,z,Driven.script_along a sc,meeting a m,(a.radial e z).mp r,
    (or_congr Iff.rfl (a z x)).mp t⟩

#print axioms meeting
#print axioms move

end Binary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
