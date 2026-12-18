import RHPowersBoundary

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- The internal power of two dominates its exponent, even at zero.
    The induction records the difference after reserving one unit. -/
theorem powers_growth (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e t) (pow : rpow_at Q e o t j k) : ro_less Q e o j k := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  have bound : ∀ a, IntrinsicSum Q j e a →
      ∃ b, rc_count Q e o b ∧ IntrinsicSum Q a b k := by
    refine rpow_induct pow (fun l u => ∀ a, IntrinsicSum Q l e a →
      ∃ b, rc_count Q e o b ∧ IntrinsicSum Q a b u) ?_ ?_
    · intro l u lo ue a le
      have ae := group.single ((ag_rows w lo am_refl am_refl).mp le) (zero e).1
      exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans ae (am_rev ue))⟩
    intro l m u v prev ih lm mul a ma
    obtain ⟨r,cr,mr⟩ := ih m lm
    obtain ⟨h,lr⟩ := total l r
    obtain ⟨b,rh⟩ := total r h
    have eh := az_rotate w (an_swap w lm) lr mr
    exact ⟨b,count_add w cr (count_add w (rpow_count prev) cr lr) rh,
      raq_medial w mr eh ma rh ((ri_double w ee).mp mul)⟩
  obtain ⟨a,ja⟩ := total j e
  obtain ⟨b,cb,ab⟩ := bound a ja
  obtain ⟨h,eb⟩ := total e b
  exact ⟨h,ro_rise w (roc_nonnegative w cb) (ro_unit w) (an_swap w eb),az_rotate w ja eb ab⟩

/-- With k=2^(2j), the error in the normalization used by
    TraceApproach satisfies j·(4D)<1. -/
theorem powers_accuracy (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e t) (cj : rc_count Q e o j)
    (jj : IntrinsicSum Q j j l) (pow : rpow_at Q e o t l k)
    (kh : am_mul Q e o k h u) (uu : IntrinsicSum Q u u v)
    (py : ro_real_square Q e o y) (vy : IntrinsicSum Q v y e) :
    ∃ H m A, IntrinsicSum Q h h H ∧ IntrinsicSum Q H H m ∧
      am_mul Q e o j m A ∧ ro_less Q e o A e := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have rk := ad_axis w kh
  have rj := am_star_axis w (rc_self w cj)
  obtain ⟨H,hh⟩ := total h h
  obtain ⟨m,HH⟩ := total H H
  obtain ⟨_,kH,_⟩ := am_total w rk H
  have kv := am_move w kH am_refl am_refl (group.single (ag_distrib w hh kh kh kH) uu)
  obtain ⟨V,km,_⟩ := am_total w rk m
  obtain ⟨Y,yy⟩ := total y y
  have VY := raq_medial w vy vy (ag_distrib w HH kv kv km) yy ee
  obtain ⟨A,jm,_⟩ := am_total w rj m
  obtain ⟨B,jV,_⟩ := am_total w rj V
  obtain ⟨C,jY,_⟩ := am_total w rj Y
  have jt := aq_comm w ((ri_double w ee).mpr jj) rj
  have bc := ag_distrib w VY jV jY jt
  have lt := shell_below w bc (ro_product w (roc_nonnegative w cj) (ro_add w py py yy) jY)
    (powers_growth w ee pow)
  have pk := rpow_positive w (ro_rise w (ro_unit w).1 (ro_unit w) ee) pow
  exact ⟨H,m,A,hh,HH,jm,(ro_dilate w pk (packet_commute w jm km jV) (am_one_right w rk)).mpr lt⟩

/-- At this precision, a single exact root meets every tolerance a
    with j·a≥1. No uniform claim about infinitesimals is used. -/
theorem powers_tolerance (w : rw_marked Q e o f M D P)
    (cj : rc_count Q e o j) (jm : am_mul Q e o j m A) (lt : ro_less Q e o A e)
    (ja : am_mul Q e o j a B) (py : ro_real_square Q e o y) (ey : IntrinsicSum Q e y B) :
    ro_less Q e o m a := by
  have pb := ro_rise w py (ro_unit w) (an_swap w ey)
  have pj : ro_positive Q e o j :=
    ⟨roc_nonnegative w cj,fun h => pb.2 ((am_zero w ja).mpr (.inl h))⟩
  obtain ⟨b,pos,ab⟩ := lt
  obtain ⟨c,by'⟩ := (an_group w).reversible.toProbeSum.total b y
  exact (ro_dilate w pj jm ja).mpr
    ⟨c,ro_rise w py pos (an_swap w by'),az_rotate w ab by' ey⟩

#print axioms powers_growth
#print axioms powers_accuracy
#print axioms powers_tolerance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
