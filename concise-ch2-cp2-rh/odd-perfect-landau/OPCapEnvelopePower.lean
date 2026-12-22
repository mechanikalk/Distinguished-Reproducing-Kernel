import OPCapMixed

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

/-- The smaller exponent gives a divisor at a fixed base.
    Positivity of the base makes this a comparison of counts. -/
theorem op_cap_envelope_exp (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (ix : rpow_at Q e o a i x) (jy : rpow_at Q e o a j y)
    (ij : Within Q e o i j) : Within Q e o x y := by
  obtain ⟨k,hk,ik⟩ := ij
  obtain ⟨z,_,ak,_⟩ := rpow_total w (cd_axis w ha) hk
  exact divisor_within w (op_period_power_count w ha ix) (op_pow_live w na jy)
    ⟨z,op_period_power_count w ha ak,(rpow_add_iff w ix ak ik).mp jy⟩

/-- The smaller base can be zero. Increase the base first,
    then increase the exponent at the positive upper base. -/
theorem op_cap_envelope_power (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (ix : rpow_at Q e o a i x) (jy : rpow_at Q e o b j y)
    (ab : Within Q e o a b) (ij : Within Q e o i j) : Within Q e o x y := by
  obtain ⟨z,_,bi,_⟩ := rpow_total w (cd_axis w hb) (rpow_count ix)
  exact within_trans w (op_pow_base w ha ix bi ab) (op_cap_envelope_exp w hb nb bi jy ij)

/-- Both alternatives for q give the same bound v+2(2v)^T.
    Multiplication by v then bounds gh for every allowed g and h. -/
theorem op_cap_envelope_base {T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (hT : rc_count Q e o T) :
    ∃ K, rc_count Q e o K ∧ (¬ SameRow Q K o) ∧
      ∀ u q h g G P' J S, Within Q e o u T → rc_count Q e o h → IntrinsicSum Q h e q →
        rc_count Q e o g → Within Q e o g v → am_mul Q e o g h G →
        rpow_at Q e o g u P' → rpow_at Q e o d u J → am_mul Q e o P' J S →
        (Within Q e o q v ∨ ∃ s, IntrinsicSum Q S S s ∧ Within Q e o q s) →
        Within Q e o G K := by
  have hd := rc_succ (count_one w) two
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,ha,vd⟩ := cd_mul w hv hd
  obtain ⟨b,_,at',_⟩ := rpow_total w (cd_axis w ha) hT
  have hb := op_period_power_count w ha at'
  obtain ⟨c,bb⟩ := plus b b
  obtain ⟨r,vc⟩ := plus v c
  have hc := count_add w hb hb bb
  have hr := count_add w hv hc vc
  have nr : ¬ SameRow Q r o := fun ro => nv (ro_proper w (roc_nonnegative w hv)
    (roc_nonnegative w hc) ((ag_rows w am_refl am_refl ro).mp vc)).1
  obtain ⟨K,hK,vr⟩ := cd_mul w hv hr
  refine ⟨K,hK,aq_live w vr nv nr,?_⟩
  intro u q h g G P' J S ut hh he hg gv gh gu du pj alt
  have qr : Within Q e o q r := by
    rcases alt with qv|⟨s,ss,qs⟩
    · exact within_trans w qv ⟨c,hc,vc⟩
    obtain ⟨x,hx,gd⟩ := cd_mul w hg hd
    have xa := op_within_mul w hd gv (aq_comm w gd (cd_axis w hd)) (aq_comm w vd (cd_axis w hd))
    have sb := op_cap_envelope_power w hx ha (aq_live w vd nv (roc_live w (count_one w) two))
      ((rpow_product w gd gu du).mpr pj) at' xa ut
    exact within_trans w qs (within_trans w (op_limit_add w sb sb ss bb) ⟨v,hv,an_swap w vc⟩)
  exact op_mul_limits w hv hh gv (within_trans w ⟨e,count_one w,he⟩ qr) gh vr

#print axioms op_cap_envelope_exp
#print axioms op_cap_envelope_power
#print axioms op_cap_envelope_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
