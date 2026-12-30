import BLongUnique

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Compare two clearings on the very same row and side. -/
theorem blong_common (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (ha : rc_count Q e o a) (hr : rc_count Q e o r) (hn : rc_count Q e o n)
    (hl : rc_count Q e o l) (hq : rc_count Q e o q)
    (left : BLongError Q e o G a r n l t x) (right : BLongError Q e o G a r n q t y)
    (qx : am_mul Q e o q x u) (ly : am_mul Q e o l y v) : SameRow Q u v := by
  obtain ⟨_,_,ql⟩ := cd_mul w hq hl
  exact blong_unique w data hr hn (blong_enlarge w data hr hn ha hl hq ql left qx)
    (blong_enlarge w data hr hn ha hq hl (aq_comm w ql (cd_axis w hl)) right ly)

#print axioms blong_common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
