import OPIsolateRemainder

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


/-- Each summand of aG is bounded separately under the doubled
    scale. This step is independent of divisor readings. -/
theorem op_isolate_halves {I T E C S L W : X} (w : rw_marked Q e o f M D P)
    (hI : rc_count Q e o I) (it : am_mul Q e o I T E) (el : Within Q e o E L)
    (hc : rc_count Q e o C) (ic : am_mul Q e o I C S) (sa : Within Q e o S a)
    (ha : rc_count Q e o a) (hm : rc_count Q e o m)
    (am : am_mul Q e o a m n) (hh : rc_count Q e o h) (ht : Within Q e o h T)
    (hg : rc_count Q e o g) (lg : am_mul Q e o L g y) (yn : Smaller Q e o y n)
    (hj : am_mul Q e o h g j) (cm : am_mul Q e o C m z) (wz : Within Q e o W z)
    (ij : am_mul Q e o I j b) (iw : am_mul Q e o I W c) :
    Smaller Q e o b n ∧ Within Q e o c n := by
  obtain ⟨x,_,ih⟩ := cd_mul w hI hh
  have xl := within_trans w (op_within_mul w hI ht ih it) el
  have hb := count_mul w hI (count_mul w hh hg hj) ij
  have bg := am_compose w ih hj ij
  obtain ⟨d,_,sm⟩ := cd_mul w (count_mul w hI hc ic) hm
  exact ⟨op_limit_strict w hb (count_mul w ha hm am)
    (op_within_mul w hg xl (aq_comm w bg (cd_axis w hg)) (aq_comm w lg (cd_axis w hg))) yn,
    within_trans w (op_within_mul w hI wz iw (op_reassociate w ic cm sm))
      (op_within_mul w hm sa (aq_comm w sm (cd_axis w hm)) (aq_comm w am (cd_axis w hm)))⟩

/-- With I=2H, add the two bounds then cancel the full power a. -/
theorem op_isolate_scale {H I T E C S L G W : X} (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o H) (hh : IntrinsicSum Q H H I)
    (it : am_mul Q e o I T E) (el : Within Q e o E L)
    (hc : rc_count Q e o C) (ic : am_mul Q e o I C S) (sa : Within Q e o S a)
    (ha : rc_count Q e o a) (hm : rc_count Q e o m)
    (am : am_mul Q e o a m n) (hh' : rc_count Q e o h) (ht : Within Q e o h T)
    (hg : rc_count Q e o g) (lg : am_mul Q e o L g y) (yn : Smaller Q e o y n)
    (hG : rc_count Q e o G) (aG : am_mul Q e o a G i)
    (hj : am_mul Q e o h g j) (hw : rc_count Q e o W) (jw : IntrinsicSum Q j W i)
    (cm : am_mul Q e o C m z) (wz : Within Q e o W z)
    (hx : am_mul Q e o H G x) : Smaller Q e o x m := by
  have hI := count_add w hH hH hh
  have hj' := count_mul w hh' hg hj
  obtain ⟨b,_,ij⟩ := cd_mul w hI hj'
  obtain ⟨c,_,iw⟩ := cd_mul w hI hw
  obtain ⟨first,second⟩ := op_isolate_halves w hI it el hc ic sa ha hm am hh' ht hg lg yn hj cm wz ij iw
  obtain ⟨r,hr,rj⟩ := cd_mul w hH hj'
  obtain ⟨s,hs,sw⟩ := cd_mul w hH hw
  obtain ⟨u,_,hi⟩ := cd_mul w hH (count_mul w ha hG aG)
  have hu := op_isolate_half w (count_mul w ha hm am) hr hs (ad_right w (an_group w) hh rj rj ij)
    (ad_right w (an_group w) hh sw sw iw) (ag_distrib w jw rj sw hi) first second
  have xa := am_compose w hx (aq_comm w aG (cd_axis w hG)) hi
  exact op_isolate_pull w ha hm (count_mul w hH hG hx) am (aq_comm w xa (cd_axis w ha))
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ hu

#print axioms op_isolate_halves
#print axioms op_isolate_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
