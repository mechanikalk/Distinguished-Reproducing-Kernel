import OPFortLength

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

/-- Removing the exceptional block leaves a square r. The return
    at length 7(k+1) bounds r, while 13r already dominates p^k. -/
theorem op_fort_bound {F S R J : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (seven : IntrinsicSum Q t l S) (fourteen : IntrinsicSum Q S S R)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (sb : am_mul Q e o S b m) (om : ¬ CountDvd Q e o d m)
    (je : IntrinsicSum Q J e R) (hj : CountPrime Q e o J)
    (jr : am_mul Q e o J r m) (hy : rc_count Q e o y)
    (yy : am_mul Q e o y y r) (rest : DivisorRead Q e o r c v)
    (va : SameRow Q v a) (sr : CountDvd Q e o S r) : False := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hF := rc_succ hl five
  have hs := op_seven_prime w two three four seven
  have hr := count_mul w hy hy yy
  have rm : CountDvd Q e o r m := ⟨J,hj.1,aq_comm w jr (cd_axis w hr)⟩
  obtain ⟨j,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨g,_,gg⟩ := cd_mul w hF hF
  obtain ⟨big,fp⟩ := op_fort_length w two three four five seven hp odd pow first ke
    sb om rm sr hy yy rest va gg
  obtain ⟨L,hL,sj⟩ := cd_mul w hs.1 (rc_succ (rpow_count pow) ke)
  obtain ⟨N,_,ll⟩ := cd_mul w hL hL
  obtain ⟨I,_,ss⟩ := cd_mul w hs.1 hs.1
  have sy := (count_euclid w hs hy hy yy sr).elim (fun u => u) (fun u => u)
  have iv := op_pair_dvd w hs.1 hy sy sy ss yy
  have hit := op_unscale w hs.2.1 hs.1 ss sb (cd_trans w iv rm)
  obtain ⟨z,x,pz,ex,mx⟩ := op_sept_repeat w hs hp pow first sb hit ke sj
  have ha := (count_read_counts w first.2).1
  have rr := op_stair_square w two hp pow rest (cd_move w (cd_self w ha) (am_rev va) am_refl)
    (fun dr => om (cd_trans w dr rm)) hy yy pz ex (cd_trans w rm mx) ll
  have nl := aq_live w sj hs.2.1 (roc_live w (rpow_count pow) ke)
  have bound := divisor_within w hr (aq_live w ll nl nl) rr
  obtain ⟨X',hX,cc⟩ := cd_mul w hr hr
  obtain ⟨Y,hY,px⟩ := cd_mul w hp.1 hX
  obtain ⟨Z,_,ly⟩ := cd_mul w hl hY
  have low := op_sept_growth w two three four five seven gg hp.1 fp pow ke big hr bound sj ll cc px ly
  obtain ⟨U,hU,pr⟩ := cd_mul w hp.1 hr
  obtain ⟨V,_,lu⟩ := cd_mul w hl hU
  have vr := am_compose w lu (am_compose w pr cc px) ly
  have ru := divisor_within w hr (aq_live w pr hp.2.1 rest.1)
    ⟨p,hp.1,aq_comm w pr (cd_axis w hr)⟩
  have dl : Within Q e o d l := within_trans w ⟨e,one,three⟩ ⟨e,one,four⟩
  have rv := op_mul_limits w hl hs.1 dl (within_trans w (divisor_within w hs.1 rest.1 sr) ru)
    ((ri_double w two).mpr fourteen) lu
  have cap := op_within_mul w hr (within_trans w ⟨e,one,je⟩ rv)
    (aq_comm w jr (cd_axis w hr)) (aq_comm w vr (cd_axis w hr))
  have bm := divisor_within w (count_read_counts w first.2).2.2 (aq_live w jr hj.2.1 rest.1)
    ⟨S,hs.1,aq_comm w sb (cd_axis w (count_read_counts w first.2).2.2)⟩
  exact read_no_back w low (within_trans w (op_sum_bound w first) (within_trans w bm cap))

#print axioms op_fort_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
