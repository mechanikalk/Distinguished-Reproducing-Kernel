import BGeReturn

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

/-- The affine cells outside F, infinity, and the l marked hits
    together give the existing projective count. -/
def BGbSplit (Q : X → X → Prop) (e o A B p l : X) (F : X → X → Prop) : Prop :=
    ∃ a b d N, BARead Q e o A B p F a b ∧ rc_count Q e o a ∧
      IntrinsicSum Q a e d ∧ IntrinsicSum Q d l N ∧ BUCount Q e o A B p N ∧
      rc_count Q e o N ∧ ¬ SameRow Q N o

/-- Count the remaining affine cells on this grid. Adding infinity and
    the common number of marked hits recovers its projective count. -/
theorem bgb_gate (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h)
    (prime : CountPrime Q e o n) (common : BCeTotal Q e o A B h n r l)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h) (wide : BCeWide Q e o r p) :
    BGbSplit Q e o A B p l (BCeGate Q e o n r) := by
  have hA := be_integer w ar
  have hB := be_integer w br
  obtain ⟨N,grid,hN,_⟩ := ((bu_reading w hA hB mask).2.1 p hp).1
  obtain ⟨m,c,u,pp,all,ce⟩ := id grid
  obtain ⟨k,a,s,b,both,rest,ka,_⟩ :=
    bqt_split (C:=BVMarked Q e o p (BCeGate Q e o n r)) w all
      (fun t _ => bce_gate w prime hr hp wide pp t)
  obtain ⟨q,v,square,tally⟩ := (common.2 p hp ph wide).1
  have same := count_read_unique w
    (T:=fun t => BUHit Q e o A B p t ∧ BVMarked Q e o p (BCeGate Q e o n r) t)
    (U:=fun t => BUHit Q e o A B p t ∧ BVMarked Q e o p (BCeGate Q e o n r) t)
    (fun _ _ _ _ xy => ⟨fun hit =>
      ⟨bu_hit_move w hit.1 am_refl xy,bce_mark_move w hit.2 xy⟩,
      fun hit => ⟨bu_hit_move w hit.1 am_refl (am_rev xy),bce_mark_move w hit.2 (am_rev xy)⟩⟩)
    both tally (am_congr w pp square am_refl am_refl)
  obtain ⟨d,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  exact ⟨a,b,d,N,⟨m,pp,rest⟩,(count_read_counts w rest).2.1,ae,
    (ag_rows w am_refl same.1 am_refl).mp (bp_swap w (an_swap w ka) ce ae),
    grid,hN,roc_live w (count_read_counts w all).2.1 ce⟩

/-- A single retained prime can be chosen wide enough for the entire
    box and beyond any given threshold, with the other exclusions intact. -/
theorem bgb_region (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (hr : rc_count Q e o r)
    (outside : BVOutside Q e o C) (ht : rc_count Q e o t) :
    ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ BCeWide Q e o r p ∧
      C p ∧ Smaller Q e o t p := by
  obtain ⟨p,_,hp,_,ok⟩ := bv_witness w (bv_join w (bv_keep hh nh)
    (bv_join w (bce_wide w hr) (bv_join w outside (bce_after w ht))))
  exact ⟨p,hp,ok⟩

#print axioms BGbSplit
#print axioms bgb_gate
#print axioms bgb_region
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
