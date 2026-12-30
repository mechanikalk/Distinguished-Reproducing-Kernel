import OPManyUniform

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

/-- The escaping power has base beyond the cutoff. The large
    divisor test makes it a single occurrence, so even the base
    avoids the chosen product. -/
theorem op_many_fresh {B E F D' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g F)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (dr : CountDvd Q e o d r)
    (hk : rc_count Q e o k) (dk : am_mul Q e o d k i) (fac : OPFact Q e o i B)
    (fk : am_mul Q e o F k u) (ru : am_mul Q e o r u v) (vv : am_mul Q e o v v D')
    (hE : rc_count Q e o E) (nE : ¬ SameRow Q E o)
    (cover :
    ∃ c y a U, rc_count Q e o c ∧ (¬ SameRow Q c o) ∧ rpow_at Q e o c t y ∧
          OPSilent Q e o a ∧ CountDvd Q e o a B ∧ am_mul Q e o y E U ∧ Smaller Q e o U a ∧
          ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i v → CountDvd Q e o i c) :
    ∃ j x a n p q, OPResidueBand Q e o k j ∧ am_mul Q e o F j x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o p ∧
      Smaller Q e o v p ∧ Within Q e o p D' ∧ rc_count Q e o q ∧
      am_mul Q e o p q n ∧ (¬ CountDvd Q e o p E) ∧
      ∃ y, am_mul Q e o r q y ∧ Within Q e o y x := by
  have hd := rc_succ (count_one w) two
  have hf := count_mul w hd hg dg
  have nf := aq_live w dg (roc_live w (count_one w) two) ng
  obtain ⟨c,y,A,U,hc,nc,ct,ha,ab,ye,ua,all⟩ := cover
  have hy := op_period_power_count w hc ct
  have hu := count_mul w hy hE ye
  have nu := aq_live w ye (op_pow_live w nc ct) nE
  obtain ⟨j,x,a,n,p,z,s,hj,nj,jk,fj,xx,ae,hp,pz,sn,miss⟩ :=
    op_stride_peak w two hg ng dg hk dk fac ha ab hu nu ua
  have hx := count_mul w hf hj fj
  have nx := aq_live w fj nf nj
  have hv := count_mul w hr (count_mul w hf hk fk) ru
  obtain ⟨l,hl,rx⟩ := cd_mul w hr hx
  obtain ⟨b,_,ll⟩ := cd_mul w hl hl
  have lv := op_within_mul w hr (op_within_mul w hf jk fj fk) rx ru
  have low := op_wide_size w two hr nr dr hx nx xx ae rx ll
  have nn := roc_live w (count_mul w hx hx xx) ae
  have nd := within_trans w low.2.2 (op_double_band_square w hl hv lv ll vv)
  have sb := within_trans w (divisor_within w (op_period_power_count w hp.1 pz) nn sn) nd
  have vp := (op_bound w hp.1 hv).resolve_left fun pv =>
    miss (cd_trans w (op_cover_cube w two three hv vv hc ct all hp.1 hp.2.1 pv pz sb) ⟨E,hE,ye⟩)
  have pn : CountDvd Q e o p n := by
    rcases rc_cases (rpow_count pz) with zo|⟨j',hj',je⟩
    · have se := (rpow_zero_iff w (cd_axis w hp.1) zo).mp pz
      exact (miss ⟨U,hu,am_move w am_one_left (am_rev se) am_refl am_refl⟩).elim
    obtain ⟨z',_,pj,_⟩ := rpow_total w (cd_axis w hp.1) hj'
    exact cd_trans w ⟨z',op_period_power_count w hp.1 pj,(rpow_step w pj je).mp pz⟩ sn
  obtain ⟨q,hq,pq⟩ := id pn
  have lp := op_limit_strict w hl hp.1 lv vp
  have free := (op_large w hx nx xx ae hp (op_limit_strict w hx hp.1 low.1 lp) hq pq).2.1
  have sp := op_power_cancel w hp pz hq hp.1 free (aq_comm w pq (cd_axis w hq)) sn
  obtain ⟨v',_,rq⟩ := cd_mul w hr hq
  refine ⟨j,x,a,n,p,q,⟨hj,nj,jk⟩,fj,xx,ae,hp,vp,within_trans w (divisor_within w hp.1 nn pn) nd,
    hq,pq,?_,v',rq,op_wide_ratio w hx nx xx ae hr rx lp hq pq rq⟩
  exact fun pe => miss (cd_trans w (cd_trans w sp pe) ⟨y,hy,aq_comm w ye (cd_axis w hE)⟩)

#print axioms op_many_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
