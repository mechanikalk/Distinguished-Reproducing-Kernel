import OPFive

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

/-- If the first even root y exceeds m, the next hit is beyond
    m+2(u+2) for every u with u² ≤ 2m. The extra two steps
    come from t>u and r=t+1 in the reflected gap. -/
theorem op_root_cutoff (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hm : rc_count Q e o m) (hu : rc_count Q e o u)
    (uu : am_mul Q e o u u h) (mm : IntrinsicSum Q m m j) (hj : Within Q e o h j)
    (ue : IntrinsicSum Q u e k) (ke : IntrinsicSum Q k e v)
    (mv : IntrinsicSum Q m v a) (av : IntrinsicSum Q a v b)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y) (yp : Smaller Q e o y p)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e s) (ps : CountDvd Q e o p s)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x) (yx : Smaller Q e o y x)
    (xx : am_mul Q e o x x i) (ie : IntrinsicSum Q i e l) (pl : CountDvd Q e o p l)
    (xb : Within Q e o x b) : Within Q e o y m := by
  apply (op_bound w hy hm).resolve_right
  intro my
  obtain ⟨r,hr,nr,yr⟩ := id yp
  obtain ⟨t,ht,te⟩ := (rc_cases hr).resolve_left nr
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨g,_,tt⟩ := cd_mul w ht ht
  obtain ⟨n,yn⟩ := plus y y
  have ng := op_reflection_gap w two hp odd hy dy yy ce ps yr ht te tt yn
  have ut : Smaller Q e o u t := by
    apply (op_bound w ht hu).resolve_left
    intro tu
    obtain ⟨q,_,qt⟩ := cd_mul w hu ht
    have gj := op_target_bound w ht tu tt qt
      (op_target_bound w hu tu (aq_comm w qt (cd_axis w ht)) uu hj)
    obtain ⟨z,mz⟩ := plus m y
    obtain ⟨q,hq,_,mq⟩ := id my
    have zn := (op_shift w (an_swap w mz) yn).mpr ⟨q,hq,mq⟩
    exact read_no_back w my ((op_shift w mz mm).mp (within_trans w zn (within_trans w ng gj)))
  obtain ⟨q,hq,nq,uq⟩ := ut
  obtain ⟨z,hz,ze⟩ := (rc_cases hq).resolve_left nq
  have kt : Within Q e o k t := ⟨z,hz,bezout_translate w (an_swap w ze) ue uq⟩
  have vr := (op_shift w (an_swap w ke) (an_swap w te)).mpr kt
  obtain ⟨z,_,_,_,_,_,_,_,pp,zy,_,_,_,least⟩ := op_next w two hp odd hy dy yp yy ce ps
  obtain ⟨a',pr⟩ := plus p r
  have az := (an_group w).cancel (az_rotate w yr (an_swap w pr) pp) (an_swap w zy) am_refl
  have ax : Within Q e o a' x := within_trans w
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr az⟩ (least x i l hx dx yx xx ie pl)
  obtain ⟨c',yv⟩ := plus y v
  have cp := (op_shift w yv yr).mpr vr
  obtain ⟨j',cv⟩ := plus c' v
  obtain ⟨s',pv⟩ := plus p v
  have js := (op_shift w (an_swap w cv) (an_swap w pv)).mpr cp
  have sa := (op_shift w pv pr).mpr vr
  have jb := within_trans w js (within_trans w sa (within_trans w ax xb))
  have ca := (op_shift w (an_swap w cv) (an_swap w av)).mp jb
  exact read_no_back w my ((op_shift w (an_swap w yv) (an_swap w mv)).mp ca)

/-- The same initial segment tests every even input in a block.
    Each prime at most the current input has its first even hit in
    that segment, so no comparison inside the block is needed. -/
theorem op_history_window (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hm : rc_count Q e o m) (hu : rc_count Q e o u)
    (uu : am_mul Q e o u u h) (mm : IntrinsicSum Q m m j) (hj : Within Q e o h j)
    (ue : IntrinsicSum Q u e k) (ke : IntrinsicSum Q k e v)
    (mv : IntrinsicSum Q m v a) (av : IntrinsicSum Q a v b)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (mx : Smaller Q e o m x) (xb : Within Q e o x b)
    (xx : am_mul Q e o x x i) (ie : IntrinsicSum Q i e l) :
    CountPrime Q e o l ↔
      ∀ y c s, rc_count Q e o y → CountDvd Q e o d y → Within Q e o y m →
        am_mul Q e o y y c → IntrinsicSum Q c e s → CountCoprime Q e o l s := by
  have nx : ¬ SameRow Q x o := fun xo => read_no_back w mx
    ⟨m,hm,(ag_rows w (am_rev xo) am_refl am_refl).mp
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) m).1⟩
  constructor
  · intro prime y c s hy dy ym yy ce
    have yx := (op_bound w hx hy).resolve_left (fun xy => read_no_back w mx (within_trans w xy ym))
    exact (op_history w two hx nx dx xx ie).mp prime y c s hy dy yx yy ce
  intro clear
  apply (op_sieve w hx nx xx ie).mpr
  intro p hp px pl
  have hd := rc_succ (count_one w) two
  have odd : ¬ CountDvd Q e o d p := by
    intro dp
    obtain ⟨z,hz,dz⟩ := cd_diff w hd (count_one w) (cd_trans w dx ⟨x,hx,xx⟩)
      (cd_trans w dp pl) ie
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hz dz).1)
  obtain ⟨y,c,s,hy,_,dy,yp,yy,ce,ps⟩ := op_even_root w two hp odd ⟨x,i,l,hx,xx,ie,pl⟩
  have yx := (op_bound w hx hy).resolve_left (fun xy => read_no_back w yp (within_trans w px xy))
  have ym := op_root_cutoff w two hm hu uu mm hj ue ke mv av hp odd hy dy yp yy ce ps
    hx dx yx xx ie pl xb
  exact hp.2.2.1 (clear y c s hy dy ym yy ce p hp.1 pl ps)

#print axioms op_root_cutoff
#print axioms op_history_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
