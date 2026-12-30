import BVTally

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- One more actual mark removes exactly one hit whenever its
    reduction exists and is distinct from the previously marked cells. -/
theorem bv_remove (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (path : BVList Q e o A B s F) (pt : BUPoint Q e o A B x y)
    (new : BVFresh Q F x) :
    BVOutside Q e o (fun p => ∀ N, BVTally Q e o A B p F N →
      ∃ R, BVTally Q e o A B p (BVInsert Q F x y) R ∧ IntrinsicSum Q R e N) := by
  refine bv_map (bv_join w (bv_seen w hA hB pt) (bv_avoid w path pt.1 new)) ?_
  rintro p hp ⟨yes,no⟩ N ⟨m,a,r,pp,read,ae⟩
  obtain ⟨t,cell,ht,nt,tm,hit⟩ := yes m pp
  have seen : BQSeen Q e o (BVLeft Q e o A B p F) m t :=
    ⟨ht,nt,tm,hit,no y t cell⟩
  obtain ⟨b,l,rest,be⟩ := bt_take w read (fun _ _ => bv_left_move w) seen
  exact ⟨a,⟨m,b,l,pp,bv_scan rest (bv_cut w hp pp cell),be⟩,ae⟩

/-- Compare with the original projective count, retaining all the
    same marks as the prime varies. -/
def BVLoss (Q : X → X → Prop) (e o A B s : X) (F : X → X → Prop) : Prop :=
  BVOutside Q e o (fun p => ∀ N, BUCount Q e o A B p N →
    ∃ R, BVTally Q e o A B p F R ∧ IntrinsicSum Q R s N)

theorem bv_loss (w : rw_marked Q e o f M D P) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (path : BVList Q e o A B s F) : BVLoss Q e o A B s F := by
  refine (path (fun i G => BVList Q e o A B i G ∧ BVLoss Q e o A B i G) ?_ ?_).2
  · intro i io
    exact ⟨bv_empty io,bv_all w (fun _ _ N total =>
      ⟨N,bv_first total,(rc_add_zero w io).mpr am_refl⟩)⟩
  rintro i j G x y ⟨prev,loss⟩ ij pt fresh
  refine ⟨bv_insert prev ij pt fresh,bv_map (bv_join w loss (bv_remove w hA hB prev pt fresh)) ?_⟩
  rintro p _ ⟨old,remove⟩ N total
  obtain ⟨S,before,si⟩ := old N total
  obtain ⟨R,after,re⟩ := remove S before
  exact ⟨R,after,az_rotate w re (an_swap w ij) si⟩

#print axioms bv_remove
#print axioms BVLoss
#print axioms bv_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
