import BPParity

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


/-- Cancel a common signed multiple by recovering its difference. -/
theorem bp_even_diff (w : rw_marked Q e o f M D P)
    (ev : BPEven Q e o n z) (other : BPEven Q e o n y)
    (xy : IntrinsicSum Q x y z) : BPEven Q e o n x := by
  obtain ⟨a,ha,na⟩ := ev
  obtain ⟨b,hb,nb⟩ := other
  have grp := an_group w
  obtain ⟨d,bd⟩ := grp.reversible.onto b o
  obtain ⟨u,ad⟩ := grp.reversible.toProbeSum.total a d
  obtain ⟨v,nd,_⟩ := am_total w (ad_axis w na) d
  obtain ⟨_,nu,_⟩ := am_total w (ad_axis w na) u
  have yv := ag_distrib w bd nb nd (am_zero_right w (ad_axis w na))
  have eq := grp.single (ag_distrib w ad na nd nu) (ro_back w xy yv)
  exact ⟨u,whole_add w ha (whole_neg w hb bd) ad,am_move w nu am_refl am_refl eq⟩

theorem bp_even_times (w : rw_marked Q e o f M D P)
    (ev : BPEven Q e o n x) (hy : Whole Q e o y)
    (xy : am_mul Q e o x y z) : BPEven Q e o n z := by
  obtain ⟨a,ha,na⟩ := ev
  obtain ⟨b,ay,_⟩ := am_total w (am_star_axis w (whole_real w ha)) y
  obtain ⟨_,nb,_⟩ := am_total w (ad_axis w na) b
  exact ⟨b,whole_mul w ha hy ay,am_move w nb am_refl am_refl (am_rev (am_assoc w na ay xy nb))⟩

theorem bp_odd_product (w : rw_marked Q e o f M D P) (prime : CountPrime Q e o n)
    (ha : Whole Q e o a) (hb : Whole Q e o b)
    (oa : ¬ BPEven Q e o n a) (ob : ¬ BPEven Q e o n b)
    (ab : am_mul Q e o a b c) : ¬ BPEven Q e o n c := by
  intro ev
  exact ob ((bp_even_product w prime ha hb ab ev).resolve_left oa)

/-- Odd numerator rules out the anchor, independently of the denominator. -/
theorem bp_away (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hb : Whole Q e o b) (bx : am_mul Q e o b x a)
    (oa : ¬ BPEven Q e o n a) (xr : IntrinsicSum Q x n r) : ¬ SameRow Q r o := by
  intro ro
  obtain ⟨d,bn,_⟩ := am_total w (ad_axis w bx) n
  have sum := (ag_rows w am_refl am_refl ro).mp xr
  have ad := ag_distrib w sum bx bn (am_zero_right w (ad_axis w bx))
  exact oa (bp_even_neg w ⟨b,hb,aq_comm w bn (cd_axis w prime.1)⟩ (an_swap w ad))

#print axioms bp_even_diff
#print axioms bp_even_times
#print axioms bp_odd_product
#print axioms bp_away
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
