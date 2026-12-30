import BIvReturn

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

/-- The endpoint difference and its error bound the full linear
    increment by 3r. At any earlier step j the increment costs no
    more, so the left value and the error there give a bound of 5r. -/
theorem bop_between (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hj : rc_count Q e o j) (ju : Within Q e o j u)
    (hr : rc_count Q e o r) (ja : am_mul Q e o j a b) (ua : am_mul Q e o u a c)
    (lb : IntrinsicSum Q l b x) (vx : IntrinsicSum Q x v y)
    (lc : IntrinsicSum Q l c z) (tz : IntrinsicSum Q z t g)
    (ml : am_mul Q e o m l p) (mv : am_mul Q e o m v q)
    (mg : am_mul Q e o m g s) (mt : am_mul Q e o m t d) (my : am_mul Q e o m y h)
    (left : Box Q e o p r) (err : Box Q e o q r)
    (right : Box Q e o s r) (enderr : Box Q e o d r)
    (rr : IntrinsicSum Q r r i) (ii : IntrinsicSum Q i i k)
    (kr : IntrinsicSum Q k r n) (ha : Whole Q e o a) : Box Q e o h n := by
  have rm := cd_axis w hm
  obtain ⟨A,ma,_⟩ := am_total w rm a
  obtain ⟨B,mb,_⟩ := am_total w rm b
  obtain ⟨C,mc,_⟩ := am_total w rm c
  obtain ⟨Z,mz,_⟩ := am_total w rm z
  obtain ⟨Y,mx,_⟩ := am_total w rm x
  obtain ⟨R,ir⟩ := (an_group w).reversible.toProbeSum.total i r
  have hR := count_add w (count_add w hr hr rr) hr ir
  have last := bq_box_diff w right enderr (ag_distrib w tz mz mt mg) rr
  have full := bq_box_diff w last left (an_swap w (ag_distrib w lc ml mc mz)) ir
  have part : Box Q e o B R := by
    obtain ⟨v',hv,jv⟩ := ju
    have hu := count_add w hj hv jv
    rcases hs_row_cases w u o with uo|nu
    · have jo := (ro_proper w (roc_nonnegative w hj) (roc_nonnegative w hv)
        ((ag_rows w am_refl am_refl uo).mp jv)).1
      have bo := (am_zero w ja).mpr (.inl jo)
      exact ⟨o,rc_null am_refl,⟨R,hR,
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) R).1⟩,
        .inl ((am_zero w mb).mpr (.inr bo))⟩
    obtain ⟨T,jC,_⟩ := am_total w (cd_axis w hj) C
    obtain ⟨U,_,uR⟩ := cd_mul w hu hR
    have uB := packet_commute w (packet_commute w ma ja mb) (packet_commute w ma ua mc) jC
    have hB := whole_mul w (.inl hm) (whole_mul w (.inl hj) ha ja) mb
    exact be_drop w hu nu hR hB uB uR (bq_box_mul w ⟨j,hj,⟨v',hv,jv⟩,.inl am_refl⟩ full jC uR)
  have mid := be_plus w left part (ag_distrib w lb ml mb mx)
    (an_swap w (defect_assoc w ir rr ii))
  exact be_plus w mid err (ag_distrib w vx mx mv my) kr

#print axioms bop_between
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
