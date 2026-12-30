import OPProjectorUnbounded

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

/-- A nonunit cofactor of an even input norm reaches five. -/
theorem op_projector_cofactor (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n)
    (hq : rc_count Q e o q) (qn : CountDvd Q e o q n) (ne : ¬ SameRow Q q e) :
    Within Q e o g q := by
  have hd := rc_succ (count_one w) two
  have odd : ¬ CountDvd Q e o d q := by
    intro dq
    obtain ⟨j,hj,dj⟩ := cd_diff w hd (count_one w) (cd_trans w dx ⟨x,hx,xx⟩) (cd_trans w dq qn) ce
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hj dj).1)
  have nq : ¬ SameRow Q q o := fun qo => odd (cd_zero w hd qo)
  obtain ⟨r,hr,s,hs,rs⟩ := count_prime_factor w hq nq ne
  have rq : CountDvd Q e o r q := ⟨s,hs,rs⟩
  have re := op_odd_divisor_class w two three four hr.1 (fun dr => odd (cd_trans w dr rq))
    ⟨x,c,n,hx,xx,ce,cd_trans w rq qn⟩
  exact within_trans w (op_turn_size w two three four five hr re) (divisor_within w hr.1 nq rq)

/-- For an even input, once five times the endpoint covers the
    norm, a nonzero reading already forces the unit. -/
theorem op_projector_fifth (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (proj : OPBandProjector Q e o m v)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (dx : CountDvd Q e o d x)
    (xm : Within Q e o x m) (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n)
    (gm : am_mul Q e o g m a) (na : Within Q e o n a) :
    (¬ CountDvd Q e o n v) ↔ CongruentCount Q e o n v e := by
  have ht := rc_succ (rc_succ (count_one w) two) three
  have hl := rc_succ ht four
  have hg := rc_succ hl five
  have test := op_projector_nonzero w proj hx nx xm xx ce
  constructor
  · intro miss
    obtain ⟨p,hp,mp,q,hq,pq⟩ := test.mp miss
    have xp := (op_bound w hp.1 hx).resolve_left
      (fun px => read_no_back w mp (within_trans w px xm))
    have qe : SameRow Q q e := by
      apply (hs_row_cases w q e).resolve_right
      intro ne
      have qn : CountDvd Q e o q n := ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩
      have gq := op_projector_cofactor w two three four five hx dx xx ce hq qn ne
      obtain ⟨b,_,gp⟩ := cd_mul w hg hp.1
      have ab := op_growth_three_scale w hg (roc_live w hl five) mp gm gp
      have bn := op_within_mul w hp.1 gq (aq_comm w gp (cd_axis w hp.1)) pq
      exact read_no_back w ab (within_trans w bn na)
    have hn := (op_large w hx nx xx ce hp xp hq pq).2.2.2.mpr qe
    have np := am_congr w pq (am_one_right w (cd_axis w hp.1)) am_refl qe
    obtain ⟨k,hk,nk,mk⟩ := mp
    exact (op_projector_unit w proj hx nx xm xx ce).mpr
      ⟨⟨k,hk,nk,(ag_rows w am_refl am_refl (am_rev np)).mp mk⟩,
        (count_image_prime w hn.1 hn.2.1).mp hn⟩
  intro hit
  obtain ⟨mn,cover⟩ := (op_projector_unit w proj hx nx xm xx ce).mp hit
  have hc := count_mul w hx hx xx
  have hn := (count_image_prime w (rc_succ hc ce) (roc_live w hc ce)).mpr cover
  exact test.mpr ⟨n,hn,mn,cd_self w hn.1⟩

#print axioms op_projector_cofactor
#print axioms op_projector_fifth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
