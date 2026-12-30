import OPSpaceStrip

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

variable {T U V G : X}

/-- If the removed factor G covers x, then U = G V < x^T
    leaves V below the preceding power. Removing one mark from
    the family reduces its required size by the same unit. -/
theorem op_space_pick_high (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (sum : IntrinsicSum Q a T b) (enough : Within Q e o b n)
    (budget : rpow_at Q e o x T y) (hu : rc_count Q e o U) (nu : ¬ SameRow Q U o)
    (bound : Smaller Q e o U y) (hv : rc_count Q e o V)
    (gv : am_mul Q e o G V U) (xg : Within Q e o x G) (mn : IntrinsicSum Q m e n) :
    ∃ t z c, rpow_at Q e o x t z ∧ Smaller Q e o V z ∧
      IntrinsicSum Q a t c ∧ Within Q e o c m := by
  have nt : ¬ SameRow Q T o := by
    intro to'
    have ye := (rpow_zero_iff w (cd_axis w hx) to').mp budget
    exact read_no_back w bound (within_trans w
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ye⟩
      (divisor_within w (count_one w) nu ⟨U,hu,am_one_left⟩))
  obtain ⟨t,ht,te⟩ := (rc_cases (rpow_count budget)).resolve_left nt
  obtain ⟨z,_,xt,_⟩ := rpow_total w (cd_axis w hx) ht
  obtain ⟨r,_,xv⟩ := cd_mul w hx hv
  have ru := op_within_mul w hv xg (aq_comm w xv (cd_axis w hv)) (aq_comm w gv (cd_axis w hv))
  have vz := (op_bound w (op_period_power_count w hx xt) hv).resolve_left fun zv =>
    read_no_back w bound (within_trans w (op_within_mul w hx zv ((rpow_step w xt te).mp budget) xv) ru)
  obtain ⟨c,at'⟩ := (an_group w).reversible.toProbeSum.total a t
  have ce := (rc_add_step w te at').mp sum
  exact ⟨t,z,c,xt,vz,at',(op_shift w (an_swap w ce) (an_swap w mn)).mp enough⟩

/-- If j neighbors lie below the allowance k, removing them
    with the pivot leaves at least i k + T rows for i more marks. -/
theorem op_space_pick_low (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hi : rc_count Q e o i) (ie : IntrinsicSum Q i e h)
    (scale : am_mul Q e o h k a) (sum : IntrinsicSum Q a T b) (enough : Within Q e o b n)
    (mn : IntrinsicSum Q m e n) (jl : IntrinsicSum Q j l m)
    (hj : rc_count Q e o j) (jk : Smaller Q e o j k) :
    ∃ u v, am_mul Q e o i k u ∧ IntrinsicSum Q u T v ∧
      Within Q e o v l ∧ Smaller Q e o l n := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,_,ik⟩ := cd_mul w hi hk
  obtain ⟨v,ut⟩ := plus u T
  have uk := ad_right w (an_group w) ie ik am_one_left scale
  have vk := bezout_translate w uk (an_swap w ut) (an_swap w sum)
  obtain ⟨q,je⟩ := plus j e
  have lq := (rc_add_step w je (an_swap w jl)).mpr mn
  obtain ⟨g,hg,ng,jg⟩ := jk
  obtain ⟨s,hs,se⟩ := (rc_cases hg).resolve_left ng
  have qk := (op_shift w je jg).mpr ⟨s,hs,an_swap w se⟩
  obtain ⟨r,vq⟩ := plus v q
  have rn := within_trans w ((op_shift w vq vk).mpr qk) enough
  exact ⟨u,v,ik,ut,(op_shift w (an_swap w vq) (an_swap w lq)).mp rn,
    q,rc_succ hj je,roc_live w hj je,lq⟩

#print axioms op_space_pick_high
#print axioms op_space_pick_low
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
