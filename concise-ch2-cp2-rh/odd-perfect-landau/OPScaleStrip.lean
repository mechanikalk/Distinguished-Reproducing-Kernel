import OPScaleBound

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


/-- Strip F = (r−1)j−1 into E g, with E a power of r and r missing g.
    Since E returns to one modulo r−1, g+1 is a multiple of r−1. -/
theorem op_scale_strip (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r)
    (hj : rc_count Q e o j) (lj : am_mul Q e o l j s)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) (ue : IntrinsicSum Q u e s) :
    ∃ k b g x, rpow_at Q e o r k b ∧ rc_count Q e o g ∧ (¬ CountDvd Q e o r g) ∧
      am_mul Q e o b g u ∧ IntrinsicSum Q g e x ∧ Within Q e o l x := by
  obtain ⟨k,b,g,_,rb,hg,_,bg,rg⟩ := op_strip w hr hu nu
  obtain ⟨x,ge⟩ := (an_group w).reversible.toProbeSum.total g e
  have one := count_one w
  have nl : ¬ SameRow Q l o := fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  have unit := residue_symm (residue_add_multiple w one hl nl one
    (am_one_right w (cd_axis w hl)) (an_swap w le))
  have ug := residue_mul_right w hl nl (op_period_raise w hl nl unit rb) hg bg am_one_left
  have lx := residue_dvd_transport w hl (residue_add_right w hl nl ug one ue ge) ⟨j,hj,lj⟩
  exact ⟨k,b,g,x,rb,hg,rg,bg,ge,divisor_within w hl (roc_live w hg ge) lx⟩

/-- If G=Fi is a proper positive multiple of A = r^k, then gA ≤ G
    by cancelling g. Together with 2A ≤ G this yields rA ≤ 2G. -/
theorem op_scale_double_gap (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r)
    (hj : rc_count Q e o j) (lj : am_mul Q e o l j s)
    (hu : rc_count Q e o u) (ue : IntrinsicSum Q u e s)
    (hi : rc_count Q e o i) (ui : am_mul Q e o u i z)
    (nz : ¬ SameRow Q z o) (az : CountDvd Q e o a z) (diff : ¬ SameRow Q z a)
    (ra : am_mul Q e o r a y) (zz : IntrinsicSum Q z z t) : Within Q e o y t := by
  have ha := op_period_power_count w hr.1 pow
  have hd := rc_succ (count_one w) two
  have nu : ¬ SameRow Q u o := fun uo => nz ((am_zero w ui).mpr (.inl uo))
  obtain ⟨k',b,g,x,rb,hg,rg,bg,ge,lx⟩ := op_scale_strip w hr hl le hj lj hu nu ue
  obtain ⟨p,hp,bi⟩ := cd_mul w (op_period_power_count w hr.1 rb) hi
  have gp := op_reassociate w (aq_comm w bg (cd_axis w hg)) bi ui
  have np : ¬ SameRow Q p o := fun po => nz ((am_zero w gp).mpr (.inr po))
  have ap := divisor_within w ha np (op_power_cancel w hr pow hg hp rg gp az)
  obtain ⟨m,_,ga⟩ := cd_mul w hg ha
  obtain ⟨n,_,da⟩ := cd_mul w hd ha
  obtain ⟨v,gd⟩ := (an_group w).reversible.toProbeSum.total g d
  obtain ⟨c,_,va⟩ := cd_mul w (count_add w hg hd gd) ha
  have rv := (op_shift w (an_swap w le) (an_swap w ((rc_add_step w two ge).mp gd))).mpr lx
  have cz := op_limit_add w (op_within_mul w hg ap ga gp)
    (op_twice w ha nz az diff ((ri_double w two).mp da))
    (ad_right w (an_group w) gd ga da va) zz
  exact within_trans w (op_within_mul w ha rv (aq_comm w ra (cd_axis w ha))
    (aq_comm w va (cd_axis w ha))) cz

#print axioms op_scale_strip
#print axioms op_scale_double_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
