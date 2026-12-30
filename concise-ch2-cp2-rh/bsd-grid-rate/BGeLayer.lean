import BGeRest
import BGeWalk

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

/-- At the next divisor pass, the complementary indices must supply
    precisely the opposite rate for the full reading to fade. -/
theorem bge_layer (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (path : BORepeat Q e o F i G)
    (ij : IntrinsicSum Q i e j) (ok : BFsTest Q e o C)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (rate : BGeRead Q e o C G a b) (az : IntrinsicSum Q a c o) :
    BOFades Q e o F j ↔ BGeRead Q e o (fun n => ¬ C n) G c b := by
  have data := (bo_layer w src path).2
  have left := bfs_keep w data ok
  have right := bfs_keep w data (bfs_neg ok)
  refine (bfs_thin w src (bo_more path ij)).trans
    (bge_rest w (bo_repeat_data w left) (bo_repeat_data w right) (bo_repeat_data w data)
      (.inl ha) hb nb ?_ rate az)
  exact fun _ _ _ _ _ _ => bmo_loss_div w left right (bfs_add w data ok)

#print axioms bge_layer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
