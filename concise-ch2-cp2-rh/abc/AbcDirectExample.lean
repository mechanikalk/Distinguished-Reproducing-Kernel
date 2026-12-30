import AbcDirectReading

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f H : X}

/-- For every H choose 2+b = 3·3^H and 1+b = c. Then b is odd.
    Squaring has gap quotient 1+c, whose radical is exactly 3.
    Thus even at degree two the multiplier can exceed any given H. -/
theorem abc_direct_example (w : rw_marked Q e o f M D P) (hH : rc_count Q e o H) :
    ∃ d p b c n r x y z m s q U, IntrinsicSum Q e e d ∧ IntrinsicSum Q d e p ∧
      CountPrime Q e o d ∧ (¬ CountDvd Q e o d b) ∧ AbcPoint Q e o e b c n r ∧
      AbcDirectData Q e o e b c d x y z m s q U ∧ IntrinsicSum Q e c q ∧
      am_mul Q e o p U q ∧ rpow_at Q e o p H U ∧ Smaller Q e o H U := by
  have plus := (an_group w).reversible.toProbeSum.total
  have he := count_one w
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨p,three⟩ := plus d e
  have pd := abc_leg_two_prime w two
  have pp := count_prime_three w two three
  obtain ⟨A,pH,hA,nA,_⟩ := abc_power w pp.1 pp.2.1 hH
  obtain ⟨J,HJ⟩ := plus H e
  obtain ⟨L,hL,pA⟩ := cd_mul w pp.1 hA
  have pJ := rpow_succ pH HJ pA
  obtain ⟨g,hg,pg⟩ := divisor_within w pp.1 (aq_live w pA pp.2.1 nA) ⟨A,hA,pA⟩
  obtain ⟨b,eg⟩ := plus e g
  have hb := count_add w he hg eg
  have nb := abc_add_live w he hg (am_one_live w) eg
  have db := az_rotate w three eg pg
  have odd : ¬ CountDvd Q e o d b := by
    intro hit
    have dp := abc_prime_of_power w pd pp.1 pJ (cd_add w (cd_self w pd.1) hit db)
    obtain ⟨k,hk,dk⟩ := cd_diff w pd.1 he (cd_self w pd.1) dp three
    exact pd.2.2.1 (factor_one w pd.1 hk dk).1
  have cop : CountCoprime Q e o e b := by
    rintro i hi ⟨k,hk,ik⟩ _
    exact (factor_one w hi hk ik).1
  obtain ⟨c,n,r,base⟩ := abc_point_exists w he hb (am_one_live w) nb cop
  obtain ⟨x,y,z,m,s,q,U,data⟩ := abc_direct_data w base pd.1 pd.2.1
  have eb := base.2.2.2.2.2.1
  have ec := az_rotate w two eb db
  have hc := count_add w he hb eb
  have ee := (rpow_step w (rpow_one w (cd_axis w he)) two).mp data.1.1
  have cc := (rpow_step w (rpow_one w (cd_axis w hc)) two).mp data.1.2.1
  obtain ⟨Y,_,bL⟩ := cd_mul w hb hL
  have xY := abc_square_difference w he hc eb ec ee cc bL
  have Lq := (am_cancel w nb bL data.2.2.2).mpr ((an_group w).cancel xY data.1.2.2.1 am_refl)
  have Aq := am_move w pA am_refl am_refl Lq
  obtain ⟨_,⟨B,rad,_,BU⟩,_⟩ := abc_direct_reading w base pd odd data
  have pB := (rad.2 B rad.1).mp (cd_self w rad.1) p pp.1 pp.2.1
    ((count_image_prime w pp.1 pp.2.1).mp pp) ⟨A,hA,Aq⟩
  have Bp := (rad.2 p pp.1).mpr fun _ hi ni cover hit =>
    abc_prime_of_power w ((count_image_prime w hi ni).mpr cover) pp.1 (rpow_succ pH HJ Aq) hit
  have pU := am_move w BU (cd_antisymm w Bp pB) am_refl am_refl
  have pu := rpow_move w pH am_refl am_refl ((am_cancel w pp.2.1 Aq pU).mpr am_refl)
  exact ⟨d,p,b,c,n,r,x,y,z,m,s,q,U,two,three,pd,odd,base,data,
    (ag_rows w am_refl am_refl Lq).mp ec,pU,pu,abc_occurrence_growth w pp pu⟩

#print axioms abc_direct_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
