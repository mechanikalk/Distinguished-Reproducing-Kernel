import OPGapLocal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- For g = gcd(h,z), the product hg divides hz and h². If
    h² divides z², the scaled gcd gives hg dividing zg. -/
theorem op_gap_square_divisor (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (hz : rc_count Q e o z)
    (h2 : am_mul Q e o h h j) (zz : am_mul Q e o z z b) (jb : CountDvd Q e o j b) :
    CountDvd Q e o h z := by
  obtain ⟨g,hg,⟨v,hv,gv⟩,⟨u,hu,gu⟩,gen⟩ := count_gcd w hh hz
  have ng : ¬ SameRow Q g o := fun go' => nh ((am_zero w gv).mpr (.inl go'))
  obtain ⟨m,hm,hm'⟩ := cd_mul w hh hg
  obtain ⟨x,_,hx⟩ := cd_mul w hh hz
  obtain ⟨n,_,gn⟩ := cd_mul w hg hz
  have mj : CountDvd Q e o m j := ⟨v,hv,am_compose w hm' gv h2⟩
  have mx : CountDvd Q e o m x := ⟨u,hu,am_compose w hm' gu hx⟩
  have mn := gen m z x b n hm hz (aq_comm w hx (cd_axis w hz)) zz
    (aq_comm w gn (cd_axis w hz)) mx (cd_trans w mj jb)
  exact op_unscale w ng hh (aq_comm w hm' (cd_axis w hg)) gn mn

/-- The square of a count lies at or below one or at or above four. -/
theorem op_gap_no_three (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hc : rc_count Q e o c) (cc : am_mul Q e o c c t) : False := by
  have hd := rc_succ (count_one w) two
  rcases op_bound w hc (count_one w) with ce|⟨a,ha,na,ea⟩
  · have tc := op_within_mul w hc ce cc (am_one_right w (cd_axis w hc))
    exact read_no_back w ⟨d,hd,roc_live w (count_one w) two,an_swap w three⟩ (within_trans w tc ce)
  obtain ⟨k,hk,ke⟩ := (rc_cases ha).resolve_left na
  have dc : Within Q e o d c := ⟨k,hk,bezout_translate w (an_swap w ke) two ea⟩
  obtain ⟨l,four⟩ := (an_group w).reversible.toProbeSum.total t e
  obtain ⟨r,_,dr⟩ := cd_mul w hd hc
  have lt' := within_trans w (op_within_mul w hd dc (op_four w two three four) dr)
    (op_within_mul w hc dc (aq_comm w dr (cd_axis w hc)) cc)
  exact read_no_back w ⟨e,count_one w,am_one_live w,four⟩ lt'

/-- A square equal to twelve copies of l² would give a count whose
    square is three, after dividing its root by twice l. -/
theorem op_gap_six (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (six : IntrinsicSum Q t t i)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (ll : am_mul Q e o l l a) (ia : am_mul Q e o i a y) (yy : IntrinsicSum Q y y b)
    (hz : rc_count Q e o z) (zz : am_mul Q e o z z b) : False := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have ha := count_mul w hl hl ll
  obtain ⟨h,hh,dl⟩ := cd_mul w hd hl
  have nh := aq_live w dl (roc_live w (count_one w) two) nl
  obtain ⟨j,hj,h2⟩ := cd_mul w hh hh
  obtain ⟨r,_,dd⟩ := cd_mul w hd hd
  obtain ⟨s,hs,ta⟩ := cd_mul w ht ha
  have ds := op_reassociate w ((ri_double w two).mpr six) ta ia
  have rs := am_compose w dd ds ((ri_double w two).mpr yy)
  have ra := aq_quad w dl dl dd ll h2
  have tj := op_reassociate w ta (aq_comm w ra (cd_axis w ha)) (aq_comm w rs (cd_axis w hs))
  have jt := aq_comm w tj (cd_axis w hj)
  obtain ⟨c,hc,hc'⟩ := op_gap_square_divisor w hh nh hz h2 zz ⟨t,ht,jt⟩
  obtain ⟨v,_,cc⟩ := cd_mul w hc hc
  have jv := aq_quad w hc' hc' h2 cc zz
  have vt := (am_cancel w (aq_live w h2 nh nh) jv jt).mpr am_refl
  exact op_gap_no_three w two three hc (am_move w cc am_refl am_refl vt)

#print axioms op_gap_square_divisor
#print axioms op_gap_no_three
#print axioms op_gap_six
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
