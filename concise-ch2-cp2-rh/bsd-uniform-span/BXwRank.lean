import BXwBase
import BXwDrop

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

/-- The terminal layer can be fixed first. One positive charge there
    for every challenger and uniform growth at all layers give the
    same freedom test on the same preceding family. -/
theorem bxw_free (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (old : BUClosed Q e o A B C) (pt : BULive Q e o A B x)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    (BUFree Q e o A B C x ↔ BXwRoom Q e o A B h d C x) ∧
    (BXwRoom Q e o A B h d C x ↔ BXwOne Q e o A B h d i G C x) := by
  have up := bxw_below w hA hB mask nh old two prime pt
  have one := bxw_one (C:=C) (x:=x) w mask two path
  have down := bxw_drop (d:=d) (C:=C) (x:=x) w hA hB mask path
  exact ⟨⟨up,fun room => down (one room)⟩,one,fun hit => up (down hit)⟩

theorem bxw_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (hj : rc_count Q e o j) (ji : IntrinsicSum Q j e i)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BUIndependent Q e o A B i ↔ ∃ C x, BUChain Q e o A B j C ∧
      BULive Q e o A B x ∧ BXwOne Q e o A B h d i G C x := by
  constructor
  · intro ind
    obtain ⟨C,x,chain,pt,test⟩ := (bu_advance w hj ji).mp ind
    have old := (bu_closed w chain).2
    have law := bxw_free w hA hB mask nh two prime old pt path
    exact ⟨C,x,chain,pt,law.2.mp (law.1.mp ((bu_interval w old pt).mpr test))⟩
  rintro ⟨C,x,chain,pt,obs⟩
  exact ⟨_,bu_more chain ji pt (bxw_drop w hA hB mask path obs)⟩

#print axioms bxw_free
#print axioms bxw_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
