import OPAssemble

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

/-- The products 3·3 and 2·5 start with 2·3. Their remaining
    summands are three and four, so 3·3 ≤ 2p whenever 5 ≤ p. -/
theorem op_growth_base (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e m) (low : Within Q e o m p)
    (tt : am_mul Q e o t t r) (dp : am_mul Q e o d p c) : Within Q e o r c := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  obtain ⟨i,_,dt⟩ := cd_mul w hd ht
  obtain ⟨j,_,dm⟩ := cd_mul w hd (rc_succ (rc_succ ht four) five)
  have it := ad_right w (an_group w) three dt am_one_left tt
  have il := ag_distrib w (az_rotate w four two five) dt (op_four w two three four) dm
  exact within_trans w ((op_shift w it il).mpr ⟨e,one,four⟩) (op_within_mul w hd low dm dp)

/-- The next index j lies below twice i. Squaring gives a bound
    by four copies of i², hence by twice the previous power. -/
theorem op_growth_step (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hi : rc_count Q e o i) (ei : Within Q e o e i) (ij : IntrinsicSum Q i e j)
    (ii : am_mul Q e o i i r) (rr : IntrinsicSum Q r r s)
    (jj : am_mul Q e o j j b) (da : am_mul Q e o d a c)
    (sa : Smaller Q e o s a) : Within Q e o b c := by
  have hd := rc_succ (count_one w) two
  have hr := count_mul w hi hi ii
  obtain ⟨x,hx,di⟩ := cd_mul w hd hi
  obtain ⟨y,_,ds⟩ := cd_mul w hd (count_add w hr hr rr)
  have dr := (ri_double w two).mpr rr
  have xx := aq_quad w (op_four w two three four) ii di di
    (am_compose w (op_four w two three four) dr ds)
  have jx := (op_shift w ij ((ri_double w two).mp di)).mpr ei
  obtain ⟨u,_,ju⟩ := cd_mul w (rc_succ hi ij) hx
  have bu := op_within_mul w (rc_succ hi ij) jx jj ju
  have uy := op_within_mul w hx jx (aq_comm w ju (cd_axis w hx)) xx
  obtain ⟨v,hv,_,sv⟩ := sa
  exact within_trans w bu (within_trans w uy (op_within_mul w hd ⟨v,hv,sv⟩ ds da))

/-- From exponent two on, twice the square of the chain length
    is strictly smaller than the power. At each step four copies
    of the preceding power suffice, leaving a fifth copy unused. -/
theorem op_power_growth (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e m) (hp : rc_count Q e o p) (low : Within Q e o m p)
    (pow : rpow_at Q e o p k a) (ke : IntrinsicSum Q k e j)
    (jj : am_mul Q e o j j r) (rr : IntrinsicSum Q r r s) (big : Within Q e o d k) :
    Smaller Q e o s a := by
  have law := an_group w
  have one := count_one w
  have hd := rc_succ one two
  have hm := rc_succ (rc_succ (rc_succ hd three) four) five
  have np : ¬ SameRow Q p o := by
    intro po
    obtain ⟨q,hq,mq⟩ := low
    exact roc_live w (rc_succ (rc_succ hd three) four) five
      (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hq)
        ((ag_rows w am_refl am_refl po).mp mq)).1
  refine (rpow_induct pow (fun i x => rc_count Q e o x ∧ (¬ SameRow Q x o) ∧
    ∀ j r s, IntrinsicSum Q i e j → am_mul Q e o j j r → IntrinsicSum Q r r s →
      Within Q e o d i → Smaller Q e o s x) ?_ ?_).2.2 j r s ke jj rr big
  · intro i x io xe
    refine ⟨count_move w one (am_rev xe),fun xo => am_one_live w (am_trans (am_rev xe) xo),?_⟩
    rintro _ _ _ _ _ _ ⟨v,hv,dv⟩
    exact (roc_live w one two (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl io).mp dv)).1).elim
  rintro i n x y px ⟨hx,nx,ih⟩ ie py
  have hy := count_mul w hp hx py
  refine ⟨hy,aq_live w py np nx,?_⟩
  intro j' r' s' ne square twice dn
  have hn := rc_succ (rpow_count px) ie
  have hr := count_mul w (rc_succ hn ne) (rc_succ hn ne) square
  obtain ⟨c,hc,dx⟩ := cd_mul w hd hx
  have rc : Within Q e o r' c := by
    obtain ⟨b,hb,eb⟩ := (op_shift w two (an_swap w ie)).mp dn
    rcases rc_cases hb with bo|⟨g,hg,ge⟩
    · have ei := (rc_add_zero w bo).mp eb
      have xp := rpow_congr w px (rpow_one w (cd_axis w hp)) am_refl (am_rev ei)
      have nd := law.single ((ag_rows w (am_rev ei) am_refl am_refl).mp ie) two
      have jt := law.single ((ag_rows w nd am_refl am_refl).mp ne) three
      exact op_growth_base w two three four five low (am_move w square jt jt am_refl)
        (am_move w dx am_refl xp am_refl)
    have di : Within Q e o d i := ⟨g,hg,bezout_translate w (an_swap w ge) two eb⟩
    obtain ⟨u,_,nn⟩ := cd_mul w hn hn
    obtain ⟨v,uu⟩ := law.reversible.toProbeSum.total u u
    exact op_growth_step w two three four hn ⟨i,rpow_count px,an_swap w ie⟩ ne nn uu square dx
      (ih n u v ie nn uu di)
  obtain ⟨v,_,dc⟩ := cd_mul w hd hc
  obtain ⟨u,_,mx⟩ := cd_mul w hm hx
  have lx := am_compose w (op_four w two three four) dx dc
  have vu : Smaller Q e o v u := ⟨x,hx,nx,ad_right w law five lx am_one_left mx⟩
  have uy := op_within_mul w hx low (aq_comm w mx (cd_axis w hx)) (aq_comm w py (cd_axis w hx))
  have sv := op_within_mul w hd rc ((ri_double w two).mpr twice) dc
  exact (op_bound w hy (count_add w hr hr twice)).resolve_left
    (fun ys => read_no_back w vu (within_trans w uy (within_trans w ys sv)))

#print axioms op_growth_base
#print axioms op_growth_step
#print axioms op_power_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
