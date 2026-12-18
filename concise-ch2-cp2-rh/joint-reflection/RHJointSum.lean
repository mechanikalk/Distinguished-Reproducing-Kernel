import RHJointEven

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

/-- In the strip and above the radius threshold, z + z* is
    strictly negative. Here R = (d + d*)² and m = d d*. -/
theorem joint_trace_live (w : rw_marked Q e o f M D P)
    (four : IntrinsicSum Q t t k)
    (db : am_star Q e o d b) (dm : am_mul Q e o d b m) (dz : am_mul Q e o d d z)
    (dh : IntrinsicSum Q d b H) (hh : am_mul Q e o H H R)
    (zy : am_star Q e o z y) (zyT : IntrinsicSum Q z y T)
    (low : WindowLe Q e o t m) (strip : ro_less Q e o R k) :
    ¬ SameRow Q T o := by
  obtain ⟨a,pa,ta⟩ := low
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,aa⟩ := add a a
  obtain ⟨_,mm⟩ := add m m
  have ku := raq_medial w ta ta four aa mm
  obtain ⟨_,bb,_⟩ := am_total w (am_star_axis w (am_star_rev w db)) b
  have by' := am_move w bb am_refl am_refl (am_star_congr w
    (ac_star_product w db db dz bb) zy am_refl)
  have eq := residual_square w db dm dz by' dh hh zyT mm
  have lt := gap_raise w (ro_add w pa pa aa) ku strip
  exact fun zero => ro_strict w lt (am_rev ((rc_add_zero w zero).mp (an_swap w eq)))

/-- Reality of 2 + 6z² tests reality of z if z+z* is nonzero. -/
theorem joint_sum_fixed (w : rw_marked Q e o f M D P)
    (pt : ro_positive Q e o t) (ph : ro_positive Q e o h)
    (zy : am_star Q e o z y) (zyT : IntrinsicSum Q z y T) (live : ¬ SameRow Q T o)
    (zz : am_mul Q e o z z A) (ha : am_mul Q e o h A x) (tx : IntrinsicSum Q t x C) :
    am_star Q e o C C ↔ am_star Q e o z z := by
  have st := ro_self w pt.1
  have sh := ro_self w ph.1
  constructor
  · intro sc
    obtain ⟨B,yy,_⟩ := am_total w (am_star_axis w (am_star_rev w zy)) y
    obtain ⟨_,hb,_⟩ := am_total w (ad_axis w ha) B
    have xy := ac_star_product w sh (ac_star_product w zy zy zz yy) ha hb
    have same := (am_cancel w ph.2 hb ha).mpr
      (am_star_congr w xy (ro_difference w st sc tx) am_refl)
    obtain ⟨_,yz⟩ := (an_group w).reversible.onto y z
    have zero := powers_difference w zz yy yz zyT ((rc_add_zero w am_refl).mpr same)
    have gap := ((am_zero w zero).mp am_refl).resolve_right live
    exact am_star_move w zy am_refl ((rc_add_zero w gap).mp yz)
  intro sz
  exact ap_star_add w st (ac_star_product w sh (ac_star_product w sz sz zz zz) ha ha) tx tx

/-- Read the two actual faces at a single ordered pair. The partner
    contributes its reciprocal, with the same zero convention. -/
theorem joint_sum (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n)
    (four : IntrinsicSum Q t t k)
    (db : am_star Q e o d b) (dm : am_mul Q e o d b m) (dz : am_mul Q e o d d z)
    (dh : IntrinsicSum Q d b H) (hh : am_mul Q e o H H R) (zy : am_star Q e o z y) :
    ∃ r l s C h A x, K d b r ∧ L d b l ∧ ac_recip Q e o l s ∧ IntrinsicSum Q r s C ∧
      IntrinsicSum Q n n h ∧ am_mul Q e o z z A ∧ am_mul Q e o h A x ∧ IntrinsicSum Q t x C ∧
      (WindowLe Q e o t m → ro_less Q e o R k → (am_star Q e o C C ↔ am_star Q e o z z)) := by
  have pair := hs_pair_product w db dz
  obtain ⟨⟨r,kr,_⟩,l,ll,_⟩ := ac_total w d b
  have read := (kval _ _ _).mpr kr
  have other := (lval _ _ _).mpr ll
  obtain ⟨_,entry,shift⟩ := kr
  obtain ⟨_,_,ea,ar⟩ := hs_shift_move w shift (ap_unique w entry pair) am_refl
  obtain ⟨_,i,s,entry',neg,⟨_,_,ei,cs⟩,inv⟩ := ll
  have zi := (ag_rows w (ap_unique w entry' pair) am_refl am_refl).mp neg
  have cz := ro_back w ei (an_swap w zi)
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨C,rs⟩ := add r s
  obtain ⟨h,six⟩ := add n n
  obtain ⟨A,zz,_⟩ := am_total w pair.1 z
  obtain ⟨x,ha,tx⟩ := joint_even w ea cz ⟨_,ar⟩ ⟨_,cs⟩ rs zz two three six
  refine ⟨r,l,s,C,h,A,x,read,other,hs_inverse_flip w inv,rs,six,zz,ha,tx,?_⟩
  intro low strip
  obtain ⟨_,zyT⟩ := add z y
  have live := joint_trace_live w four db dm dz dh hh zy zyT low strip
  have pt := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pn := ro_rise w pt.1 (ro_unit w) three
  exact joint_sum_fixed w pt (ro_rise w pn.1 pn six) zy zyT live zz ha tx

#print axioms joint_trace_live
#print axioms joint_sum_fixed
#print axioms joint_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
