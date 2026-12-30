import OPImageModulus

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Lift the two prescribed residues past both bounds by adding
    (x+m+1)uq to a simultaneous representative. The gap from x
    is then a positive multiple of u. -/
theorem op_image_congruence (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hz : rc_count Q e o z)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (cop : CountCoprime Q e o u q) (hm : rc_count Q e o m) :
    ∃ h y, rc_count Q e o h ∧ CountDvd Q e o u h ∧ IntrinsicSum Q x h y ∧
      rc_count Q e o y ∧ Smaller Q e o x y ∧ Smaller Q e o m y ∧ CongruentCount Q e o q y z := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,ha,ax,az⟩ := crt_exists w hu hq nu nq cop hx hz
  obtain ⟨b,xm⟩ := plus x m
  obtain ⟨c,be⟩ := plus b e
  have hb := count_add w hx hm xm
  have hc := rc_succ hb be
  obtain ⟨r,hr,uq⟩ := cd_mul w hu hq
  obtain ⟨s,hs,rc⟩ := cd_mul w hr hc
  have nr := aq_live w uq nu nq
  have ns := aq_live w rc nr (roc_live w hb be)
  obtain ⟨y,as'⟩ := plus a s
  have cs := divisor_within w hc ns ⟨r,hr,aq_comm w rc (cd_axis w hc)⟩
  have cy := within_trans w cs ⟨a,ha,an_swap w as'⟩
  have above (i : X) (ib : Within Q e o i b) : Smaller Q e o i y := by
    obtain ⟨j,hj,ij⟩ := ib
    obtain ⟨l,je⟩ := plus j e
    obtain ⟨k,hk,ck⟩ := id cy
    obtain ⟨v,jk⟩ := plus j k
    obtain ⟨t,ve⟩ := plus v e
    have hv := count_add w hj hk jk
    have lk := bezout_translate w jk (an_swap w je) (an_swap w ve)
    exact ⟨t,rc_succ hv ve,roc_live w hv ve,az_rotate w (az_rotate w ij je be) lk ck⟩
  obtain ⟨h,hh,nh,xh⟩ := above x ⟨m,hm,xm⟩
  have ay := residue_add_multiple w ha hr nr hc rc as'
  have xy := residue_trans w hu (residue_symm ax) (crt_restrict w hu nu ⟨q,hq,uq⟩ ay)
  have ya := residue_symm (crt_restrict w hq nq ⟨u,hu,aq_comm w uq (cd_axis w hq)⟩ ay)
  exact ⟨h,y,hh,residue_gap_dvd w hu hh xh xy,xh,count_add w ha hs as',
    ⟨h,hh,nh,xh⟩,above m ⟨x,hx,an_swap w xm⟩,residue_trans w hq ya az⟩

#print axioms op_image_congruence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
