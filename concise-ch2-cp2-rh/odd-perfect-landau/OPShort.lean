import OPChainProduct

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

/-- A proper multiple of a positive row reaches at least its double. -/
theorem op_twice (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (nt : ¬ SameRow Q t o) (pt : CountDvd Q e o p t) (diff : ¬ SameRow Q t p)
    (pp : IntrinsicSum Q p p s) : Within Q e o s t := by
  obtain ⟨k,hk,pk⟩ := pt
  have nk : ¬ SameRow Q k o := fun ko => nt ((am_zero w pk).mpr (.inr ko))
  obtain ⟨j,hj,jk⟩ := (rc_cases hk).resolve_left nk
  have nj : ¬ SameRow Q j o := by
    intro jo
    have ke := am_rev ((rc_add_zero w jo).mp (an_swap w jk))
    exact diff (am_congr w pk (am_one_right w (cd_axis w hp)) am_refl ke)
  obtain ⟨h,hh,hj'⟩ := (rc_cases hj).resolve_left nj
  obtain ⟨c,hc,ph⟩ := cd_mul w hp hh
  obtain ⟨r,_,pj⟩ := cd_mul w hp hj
  have pe := am_one_right w (cd_axis w hp)
  exact ⟨c,hc,an_swap w (az_rotate w (ag_distrib w hj' ph pe pj) pp
    (ag_distrib w jk pj pe pk))⟩

/-- When the norm of x+i is odd, each prime return at gap p lands
    on an odd coordinate y. Its norm must then contain at least 2p. -/
theorem op_return_bound (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e b) (xi : IntrinsicSum Q x i z)
    (two : IntrinsicSum Q e e d) (odd : ¬ CountDvd Q e o d b)
    (hp : CountPrime Q e o p) (pb : CountDvd Q e o p b)
    (hy : rc_count Q e o y) (py : IntrinsicSum Q p y x)
    (yy : am_mul Q e o y y r) (re : IntrinsicSum Q r e t)
    (pp : IntrinsicSum Q p p s) : Within Q e o s t := by
  obtain ⟨v,yi⟩ := (an_group w).reversible.toProbeSum.total y i
  obtain ⟨g,hg,gz,gp⟩ := ((op_divisors w hi hx xx ae xi).1 p hp.1).2.2.mp pb
  have gv := (op_repeat w hi hx xi hg gz gp hy hp.1 py yi).mpr (cd_self w hp.1)
  have pt := op_norm_dvd w hi gv gp (op_line w hi hy yy re yi).2.1
  have hd := rc_succ (count_one w) two
  have dx := (cd_decide w hd hx).resolve_right
    (fun ox => odd (op_square_odd w two hx ox xx ae).1)
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp pb)
  have oy : ¬ CountDvd Q e o d y := fun dy =>
    op' (cd_diff w hd hp.1 dy dx (an_swap w py))
  have dt := (op_square_odd w two hy oy yy re).1
  exact op_twice w hp.1 (roc_live w (count_mul w hy hy yy) re) pt
    (fun tp => op' (cd_move w dt am_refl tp)) pp

/-- If p exceeds m and p+y=m+(u+1), then y≤u. At u²≤2m
    this forces y²+1≤m+p, too small to reach 2p. -/
theorem op_short_gap (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (ue : IntrinsicSum Q u e v) (mv : IntrinsicSum Q m v x)
    (uu : am_mul Q e o u u h) (mm : IntrinsicSum Q m m j) (hj : Within Q e o h j)
    (mp : Smaller Q e o m p) (hy : rc_count Q e o y) (py : IntrinsicSum Q p y x)
    (yy : am_mul Q e o y y r) (re : IntrinsicSum Q r e t) (pp : IntrinsicSum Q p p s) :
    ¬ Within Q e o s t := by
  intro st
  obtain ⟨d,hd,nd,md⟩ := id mp
  obtain ⟨c,hc,ce⟩ := (rc_cases hd).resolve_left nd
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,yc⟩ := plus y c
  obtain ⟨n,yd⟩ := plus y d
  have nv := (an_group w).cancel (az_rotate w md (an_swap w yd) py) mv am_refl
  have lu := rc_injective w ((rc_add_step w ce yc).mp yd) ue nv
  have yu : Within Q e o y u := ⟨c,hc,(ag_rows w am_refl am_refl lu).mp yc⟩
  obtain ⟨q,_,qy⟩ := cd_mul w hu hy
  have rj := op_target_bound w hy yu yy qy
    (op_target_bound w hu yu (aq_comm w qy (cd_axis w hy)) uu hj)
  obtain ⟨a,je⟩ := plus j e
  obtain ⟨b,me⟩ := plus m e
  obtain ⟨g,mg⟩ := plus m p
  have bp : Within Q e o b p := ⟨c,hc,bezout_translate w (an_swap w ce) me md⟩
  have ag := (op_shift w (az_rotate w mm me je) mg).mpr bp
  have ta := (op_shift w (an_swap w re) (an_swap w je)).mpr rj
  exact read_no_back w mp ((op_shift w pp (an_swap w mg)).mp
    (within_trans w st (within_trans w ta ag)))

/-- Separation only through m suffices when the omitted tail has length
    u+1 with u²≤m+m and the test already includes gap two. -/
theorem op_short_window (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hm : rc_count Q e o m) (hu : rc_count Q e o u) (ue : IntrinsicSum Q u e v)
    (mv : IntrinsicSum Q m v x) (uu : am_mul Q e o u u h)
    (mm : IntrinsicSum Q m m j) (hj : Within Q e o h j)
    (two : IntrinsicSum Q e e d) (dm : Within Q e o d m)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (xi : IntrinsicSum Q x i z) :
    CountPrime Q e o b ↔ OPSeparate Q e o i x z m := by
  have hv := rc_succ hu ue
  have hx := count_add w hm hv mv
  have nx : ¬ SameRow Q x o := fun xo => roc_live w hu ue
    (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl xo).mp mv)).2
  have mx : Within Q e o m x := ⟨v,hv,mv⟩
  refine (op_sieve w hx nx xx ae).trans (Iff.trans ?_ (op_window w hi hx xx ae xi mx).symm)
  constructor
  · exact fun clear p hp pm => clear p hp (within_trans w pm mx)
  intro clear p hp px pb
  rcases op_bound w hp.1 hm with pm|mp
  · exact clear p hp pm pb
  obtain ⟨y,hy,py⟩ := px
  obtain ⟨r,_,yy⟩ := cd_mul w hy hy
  obtain ⟨t,re⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨s,pp⟩ := (an_group w).reversible.toProbeSum.total p p
  have hd := rc_succ (count_one w) two
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two zero de),
      fun _ _ hr hs => factor_two w hr hs two⟩
  exact op_short_gap w hu ue mv uu mm hj mp hy py yy re pp
    (op_return_bound w hi hx xx ae xi two (clear d pd dm) hp pb hy py yy re pp)

/-- The common multiple used to avoid the primes through m is too
    far from m to close the short interval at that same cutoff. -/
theorem op_multiple_gap (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m)
    (hu : rc_count Q e o u) (ue : IntrinsicSum Q u e v) (mv : IntrinsicSum Q m v x)
    (uu : am_mul Q e o u u h) (mm : IntrinsicSum Q m m j)
    (two : IntrinsicSum Q e e d) (dm : Within Q e o d m)
    (ml : IntrinsicSum Q m e l) (mx : CountDvd Q e o m x)
    (lx : CountDvd Q e o l x) : ¬ Within Q e o h j := by
  intro hj
  have hl := rc_succ hm ml
  have lu := cd_diff w hl hu (cd_self w hl) lx (an_swap w (az_rotate w ue (an_swap w ml) (an_swap w mv)))
  have nu : ¬ SameRow Q u o := by
    intro uo
    have ve := am_rev ((rc_add_zero w uo).mp (an_swap w ue))
    obtain ⟨k,hk,mk⟩ := cd_diff w hm (count_one w) (cd_self w hm) mx
      ((ag_rows w am_refl ve am_refl).mp mv)
    have me := (factor_one w hm hk mk).1
    obtain ⟨r,hr,dr⟩ := dm
    exact read_no_back w ⟨e,count_one w,am_one_live w,two⟩
      ⟨r,hr,(ag_rows w am_refl am_refl me).mp dr⟩
  have le := divisor_within w hl nu lu
  have mu := within_trans w ⟨e,count_one w,ml⟩ le
  obtain ⟨s,_,du⟩ := cd_mul w (rc_succ (count_one w) two) hu
  have us := ad_right w (an_group w) two am_one_left am_one_left du
  have sj := op_target_bound w hu (within_trans w dm mu) du uu hj
  obtain ⟨t,um⟩ := (an_group w).reversible.toProbeSum.total u m
  have tj := within_trans w ((op_shift w um us).mpr mu) sj
  have back := (op_shift w (an_swap w um) mm).mp tj
  exact read_no_back w ⟨e,count_one w,am_one_live w,ml⟩ (within_trans w le back)

#print axioms op_twice
#print axioms op_return_bound
#print axioms op_short_gap
#print axioms op_short_window
#print axioms op_multiple_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
