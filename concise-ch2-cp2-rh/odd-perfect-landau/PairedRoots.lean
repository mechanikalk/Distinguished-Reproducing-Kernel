import Multiplicities
import OddReadings
import TurnRoots

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h k p r s t u v x y z : X}

/-- Pair x and y when their product is congruent to either sign of the unit. -/
def CountPartner (Q : X → X → Prop) (e o p x y : X) : Prop :=
  ∃ a, am_mul Q e o x y a ∧
    (CongruentCount Q e o p a e ∨ ∃ b, IntrinsicSum Q a e b ∧ CountDvd Q e o p b)

/-- A member of the band and its successor are strictly below p. -/
theorem partner_band_bounds (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (double : IntrinsicSum Q h h d) (pred : IntrinsicSum Q d e p)
    (hx : CountBand Q e o h x) :
    (¬ SameRow Q x o) ∧ Smaller Q e o x p ∧
      ∀ z, IntrinsicSum Q x e z → Smaller Q e o z p := by
  obtain ⟨cx,⟨u,hu,_,eu⟩,r,hr,xr⟩ := hx
  have nx := roc_live w hu (an_swap w eu)
  have nh : ¬ SameRow Q h o := fun ho => nx
    (ro_proper w (roc_nonnegative w cx) (roc_nonnegative w hr)
      ((ag_rows w am_refl am_refl ho).mp xr)).1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,rs⟩ := plus r h
  have hs := count_add w hr hh rs
  have ns : ¬ SameRow Q s o := fun so => nh
    (ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hh)
      ((ag_rows w am_refl am_refl so).mp rs)).2
  have xs := az_rotate w xr rs double
  obtain ⟨t,se⟩ := plus s e
  exact ⟨nx,⟨t,rc_succ hs se,roc_live w hs se,az_rotate w xs se pred⟩,
    fun _ xe => ⟨s,hs,ns,an_swap w (az_rotate w (an_swap w xs) xe pred)⟩⟩

/-- A positive count below a prime has no nonunit common divisor with it. -/
theorem partner_coprime (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xp : Smaller Q e o x p) :
    CountCoprime Q e o x p := by
  rintro c hc cx ⟨k,hk,ck⟩
  rcases hp.2.2.2 c k hc hk ck with ce|ke
  · exact ce
  have cp := am_congr w (am_one_right w (cd_axis w hc)) ck am_refl (am_rev ke)
  exact (fixed_small_nonmultiple w hp.1 hp.2.1 hx nx xp (cd_move w cx cp am_refl)).elim

/-- Of two complementary counts summing to 2h+1, one is at most h.
    If r = h + (k+1), cancelling the step gives b+k = h. -/
theorem partner_fold (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (double : IntrinsicSum Q h h d) (pred : IntrinsicSum Q d e p)
    (hr : rc_count Q e o r) (rb : IntrinsicSum Q r b p) :
    Within Q e o r h ∨ Within Q e o b h := by
  rcases rc_distance w hr hh with ⟨u,hu,ru|hu'⟩
  · exact .inl ⟨u,hu,ru⟩
  rcases rc_cases hu with uo|⟨k,hk,ku⟩
  · exact .inl ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_rev ((rc_add_zero w uo).mp hu'))⟩
  have g := an_group w
  have plus := g.reversible.toProbeSum.total
  obtain ⟨s,ub⟩ := plus u b
  obtain ⟨t,he⟩ := plus h e
  have st := g.cancel (az_rotate w hu' ub rb) (az_rotate w double he pred) am_refl
  obtain ⟨v,bk⟩ := plus b k
  have vh := rc_injective w ((rc_add_step w ku bk).mp (an_swap w ub)) he st
  exact .inr ⟨k,hk,(ag_rows w am_refl am_refl vh).mp bk⟩

/-- A partner cannot be zero or one. In the latter case the product
    would force x = 1 or force p to divide the positive count x+1 below p. -/
theorem partner_above (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hh : rc_count Q e o h)
    (double : IntrinsicSum Q h h d) (pred : IntrinsicSum Q d e p)
    (hx : CountBand Q e o h x) (hy : rc_count Q e o y) (pair : CountPartner Q e o p x y) :
    Smaller Q e o e y := by
  obtain ⟨a,xy,test⟩ := pair
  obtain ⟨_,xp,step⟩ := partner_band_bounds w hh double pred hx
  have nd : ¬ SameRow Q d o := fun h =>
    hp.2.2.1 (am_rev ((rc_add_zero w h).mp (an_swap w pred)))
  have ep : Smaller Q e o e p := ⟨d,count_add w hh hh double,nd,an_swap w pred⟩
  rcases rc_cases hy with yo|⟨k,hk,ky⟩
  · have ao := (am_zero w xy).mpr (.inr yo)
    have pe : CountDvd Q e o p e := by
      rcases test with ae|⟨b,ab,pb⟩
      · exact residue_dvd_transport w hp.1 ae (cd_zero w hp.1 ao)
      exact cd_move w pb am_refl (am_rev ((rc_add_zero w ao).mp (an_swap w ab)))
    exact (fixed_small_nonmultiple w hp.1 hp.2.1 (count_one w) (am_one_live w) ep pe).elim
  refine ⟨k,hk,?_,an_swap w ky⟩
  intro ko
  have ey := (rc_add_zero w ko).mp (an_swap w ky)
  have xa := am_congr w (am_one_right w (cd_axis w hx.1)) xy am_refl ey
  rcases test with ae|⟨b,ab,pb⟩
  · have xe := residue_small_eq w hp.1 hx.1 (count_one w) xp ep
      (residue_trans w hp.1 (residue_of_row w hp.1 hp.2.1 hx.1 xa) ae)
    exact odd_no_back w hx.2.1 ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xe⟩
  have xb := (ag_rows w xa am_refl am_refl).mpr ab
  exact fixed_small_nonmultiple w hp.1 hp.2.1 (rc_succ hx.1 xb) (roc_live w hx.1 xb)
    (step b xb) pb

/-- Reduce an inverse modulo p and keep the lower of the two complementary
    rows. Switching to the complement changes the sign of the product. -/
theorem partner_total (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hh : rc_count Q e o h)
    (double : IntrinsicSum Q h h d) (pred : IntrinsicSum Q d e p)
    (hx : CountBand Q e o h x) :
    ∃ y, CountBand Q e o h y ∧ CountPartner Q e o p x y := by
  obtain ⟨nx,xp,_⟩ := partner_band_bounds w hh double pred hx
  obtain ⟨s,hs,a,xs,ae⟩ := count_inverse w hx.1 hp.1 hp.2.1 (partner_coprime w hp hx.1 nx xp)
  obtain ⟨q,m,r,b,hq,pq,mr,hr,hb,rb,_⟩ := count_remainder w hs hp.1 hp.2.1
  have rs := residue_add_multiple w hr hp.1 hp.2.1 hq pq (an_swap w mr)
  obtain ⟨u,_,xr⟩ := cd_mul w hx.1 hr
  have ua := residue_mul_right w hp.1 hp.2.1 rs hx.1
    (aq_comm w xr (cd_axis w hr)) (aq_comm w xs (cd_axis w hs))
  have ue := residue_trans w hp.1 ua ae
  rcases partner_fold w hh double pred hr rb with rh|bh
  · have pair : CountPartner Q e o p x r := ⟨u,xr,.inl ue⟩
    exact ⟨r,⟨hr,partner_above w hp hh double pred hx hr pair,rh⟩,pair⟩
  obtain ⟨v,hv,xb⟩ := cd_mul w hx.1 hb
  obtain ⟨t,_,xt⟩ := cd_mul w hx.1 hp.1
  have uv := ag_distrib w rb xr xb xt
  obtain ⟨z,ve⟩ := (an_group w).reversible.toProbeSum.total v e
  have tz := residue_add_right w hp.1 hp.2.1 ue hv uv (an_swap w ve)
  have pz := residue_dvd_transport w hp.1 tz ⟨x,hx.1,aq_comm w xt (cd_axis w hp.1)⟩
  have pair : CountPartner Q e o p x b := ⟨v,xb,.inr ⟨z,ve,pz⟩⟩
  exact ⟨b,⟨hb,partner_above w hp hh double pred hx hb pair,bh⟩,pair⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h k p u v x x' y z : X}

theorem pairing_below (w : rw_marked Q e o f M D P)
    (pred : IntrinsicSum Q d e p) (xd : Within Q e o x d) : Smaller Q e o x p := by
  obtain ⟨r,hr,xr⟩ := xd
  obtain ⟨s,re⟩ := (an_group w).reversible.toProbeSum.total r e
  exact ⟨s,rc_succ hr re,roc_live w hr re,az_rotate w xr re pred⟩

theorem pairing_live (w : rw_marked Q e o f M D P) (hx : CountBand Q e o h x) :
    ¬ SameRow Q x o := by
  obtain ⟨r,hr,_,er⟩ := hx.2.1
  exact roc_live w hr (an_swap w er)

/-- Two lower-half counts sum to at most the predecessor of p.
    Complete the first count to h, then the second to h. -/
theorem pairing_sum_small (w : rw_marked Q e o f M D P)
    (double : IntrinsicSum Q h h d) (pred : IntrinsicSum Q d e p)
    (yh : Within Q e o y h) (zh : Within Q e o z h) (yz : IntrinsicSum Q y z u) :
    Smaller Q e o u p := by
  obtain ⟨r,hr,yr⟩ := yh
  obtain ⟨s,hs,zs⟩ := zh
  obtain ⟨t,hz⟩ := (an_group w).reversible.toProbeSum.total h z
  have ur := an_swap w (az_rotate w (an_swap w yr) yz hz)
  have ts := an_swap w (az_rotate w (an_swap w zs) (an_swap w hz) double)
  exact pairing_below w pred (within_trans w
    (show Within Q e o u t from ⟨r,hr,ur⟩) ⟨s,hs,ts⟩)

/-- Opposite signs would force p to divide x times the sum of the two
    candidate partners. Neither factor can be a multiple of p. -/
theorem pairing_mixed (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (double : IntrinsicSum Q h h d) (pred : IntrinsicSum Q d e p)
    (hx : rc_count Q e o x) (px : ¬ CountDvd Q e o p x)
    (hy : CountBand Q e o h y) (hz : CountBand Q e o h z)
    (xy : am_mul Q e o x y a) (xz : am_mul Q e o x z b)
    (ae : CongruentCount Q e o p a e) (be : IntrinsicSum Q b e v)
    (pv : CountDvd Q e o p v) : False := by
  obtain ⟨t,yz⟩ := (an_group w).reversible.toProbeSum.total y z
  have ht := count_add w hy.1 hz.1 yz
  have nt : ¬ SameRow Q t o := fun to' =>
    pairing_live w hy (ro_proper w (roc_nonnegative w hy.1) (roc_nonnegative w hz.1)
      ((ag_rows w am_refl am_refl to').mp yz)).1
  obtain ⟨l,_,xt⟩ := cd_mul w hx ht
  have vl := residue_add_right w hp.1 hp.2.1 (residue_symm ae) (count_mul w hx hz.1 xz)
    (an_swap w be) (ag_distrib w yz xy xz xt)
  have pt := (count_euclid w hp hx ht xt (residue_dvd_transport w hp.1 vl pv)).resolve_left px
  exact fixed_small_nonmultiple w hp.1 hp.2.1 ht nt
    (pairing_sum_small w double pred hy.2.2 hz.2.2 yz) pt

/-- For two negative partners with y+c=z, the gap between the
    multiples xy+1 and xz+1 is xc. Primality makes c a multiple. -/
theorem pairing_negative_step (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (px : ¬ CountDvd Q e o p x)
    (hy : rc_count Q e o y) (hc : rc_count Q e o c) (yc : IntrinsicSum Q y c z)
    (xy : am_mul Q e o x y a) (xz : am_mul Q e o x z b)
    (ae : IntrinsicSum Q a e u) (be : IntrinsicSum Q b e v)
    (pu : CountDvd Q e o p u) (pv : CountDvd Q e o p v) :
    CongruentCount Q e o p y z := by
  obtain ⟨r,hr,xc⟩ := cd_mul w hx hc
  have ar := ag_distrib w yc xy xc xz
  have ur := an_swap w (az_rotate w (an_swap w ar) ae be)
  obtain ⟨q,hq,pq⟩ := (count_euclid w hp hx hc xc (cd_diff w hp.1 hr pu pv ur)).resolve_left px
  exact residue_add_multiple w hy hp.1 hp.2.1 hq pq yc

theorem pairing_symm (w : rw_marked Q e o f M D P)
    (hy : CountBand Q e o h y) (pair : CountPartner Q e o p x y) :
    CountPartner Q e o p y x := by
  obtain ⟨a,xy,sign⟩ := pair
  exact ⟨a,aq_comm w xy (cd_axis w hy.1),sign⟩

theorem pairing_single (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hh : rc_count Q e o h) (double : IntrinsicSum Q h h d) (pred : IntrinsicSum Q d e p)
    (hx : CountBand Q e o h x) (hy : CountBand Q e o h y) (hz : CountBand Q e o h z)
    (same : SameRow Q x x') (left : CountPartner Q e o p x y)
    (right : CountPartner Q e o p x' z) : SameRow Q y z := by
  obtain ⟨a,xy,sa⟩ := left
  obtain ⟨b,xz',sb⟩ := right
  have xz := am_move w xz' (am_rev same) am_refl am_refl
  have small {t : X} (ht : CountBand Q e o h t) : Smaller Q e o t p :=
    pairing_below w pred (within_trans w ht.2.2 ⟨h,hh,double⟩)
  have px := fixed_small_nonmultiple w hp.1 hp.2.1 hx.1 (pairing_live w hx) (small hx)
  apply residue_small_eq w hp.1 hy.1 hz.1 (small hy) (small hz)
  rcases sa with ae|⟨u,ae,pu⟩
  · rcases sb with be|⟨v,be,pv⟩
    · exact count_inverse_unique w hp.1 hp.2.1
        (show CountInverse Q e o p x y from ⟨hy.1,a,xy,ae⟩) ⟨hz.1,b,xz,be⟩
    exact (pairing_mixed w hp double pred hx.1 px hy hz xy xz ae be pv).elim
  rcases sb with be|⟨v,be,pv⟩
  · exact (pairing_mixed w hp double pred hx.1 px hz hy xz xy be ae pu).elim
  rcases rc_distance w hy.1 hz.1 with ⟨t,ht,yt|zt⟩
  · exact pairing_negative_step w hp hx.1 px hy.1 ht yt xy xz ae be pu pv
  exact residue_symm (pairing_negative_step w hp hx.1 px hz.1 ht zt xz xy be ae pv pu)

/-- When p is one more than twice a doubled count, the lower half
    above the unit has a fixed partner. The positive sign is excluded
    there, so its square plus the unit is a multiple of p. -/
theorem count_root_one_mod_four (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hk : rc_count Q e o k)
    (kk : IntrinsicSum Q k k h) (double : IntrinsicSum Q h h d)
    (pred : IntrinsicSum Q d e p) : TurnRoot Q e o p := by
  have nk : ¬ SameRow Q k o := by
    intro ko
    have ho := am_trans (am_rev ((rc_add_zero w ko).mp kk)) ko
    have do' := am_trans (am_rev ((rc_add_zero w ho).mp double)) ho
    exact hp.2.2.1 (am_rev ((rc_add_zero w do').mp (an_swap w pred)))
  have hh := count_add w hk hk kk
  obtain ⟨x,y,hx,_,⟨a,xy,sign⟩,same⟩ := count_odd_fixed w hk nk kk (CountPartner Q e o p)
    (fun _ h => partner_total w hp hh double pred h)
    (fun _ _ _ hy => pairing_symm w hy)
    (fun _ _ _ _ hx _ hy hz => pairing_single w hp hh double pred hx hy hz)
  have xx := am_move w xy am_refl (am_rev same) am_refl
  obtain ⟨b,ae,pb⟩ := sign.resolve_left (fixed_root_exclusion w hp hh double pred
    hx.1 hx.2.1 hx.2.2 xx)
  exact ⟨x,a,b,hx.1,xx,ae,pb⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d h i k m n p q r x y : X}

/-- A small residue gives the exact last summand in the division graph. -/
theorem count_class_quotient (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hr : rc_count Q e o r) (rd : Smaller Q e o r d) :
    CongruentCount Q e o d p r ↔
      ∃ k a, rc_count Q e o k ∧ am_mul Q e o d k a ∧ IntrinsicSum Q a r p := by
  constructor
  · rintro ⟨k,t,s,⟨hk,_,_,a,dk,as'⟩,div⟩
    have start : CountDivision Q e o d r o r :=
      ⟨rc_null am_refl,hr,rd,o,am_zero_right w (cd_axis w hd),
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) r).1⟩
    have sr := (residue_unique w hd div start).2
    exact ⟨k,a,hk,dk,(ag_rows w am_refl sr am_refl).mp as'⟩
  rintro ⟨k,a,hk,dk,ar⟩
  exact residue_symm (residue_add_multiple w hr hd nd hk dk (an_swap w ar))

/-- Multiplication by four is two successive doublings. -/
theorem count_class_double (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e m)
    (four : IntrinsicSum Q m e d) (hk : rc_count Q e o k)
    (dk : am_mul Q e o d k a) : ∃ h, IntrinsicSum Q k k h ∧ IntrinsicSum Q h h a := by
  obtain ⟨h,_,nk⟩ := cd_mul w (rc_succ (count_one w) two) hk
  have g := an_group w
  exact ⟨h,ad_right w g two am_one_left am_one_left nk,
    ad_right w g (az_rotate w three two four) nk nk dk⟩

theorem count_prime_even (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e n)
    (hx : rc_count Q e o x) (xx : IntrinsicSum Q x x p) : SameRow Q p n := by
  have g := an_group w
  have hn := rc_succ (count_one w) two
  obtain ⟨a,_,nx⟩ := cd_mul w hn hx
  have ap := g.single (ad_right w g two am_one_left am_one_left nx) xx
  have ne : ¬ SameRow Q n e := fun same =>
    am_one_live w (rc_injective w two (g.reversible.toProbeSum.zero (ra_origin w) e).1 same)
  have xe := (hp.2.2.2 n x hn hx (am_move w nx am_refl am_refl ap)).resolve_left ne
  exact g.single ((ag_rows w xe xe am_refl).mp xx) two

/-- The only even prime is two. Division by four leaves the other
    primes in the classes one and three. -/
theorem count_prime_classes (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e n)
    (three : IntrinsicSum Q n e m) (four : IntrinsicSum Q m e d) :
    (SameRow Q p n ∨ CongruentCount Q e o d p e) ∨ CongruentCount Q e o d p m := by
  have hm := rc_succ (rc_succ (count_one w) two) three
  have hd := rc_succ hm four
  have nd := roc_live w hm four
  obtain ⟨k,r,hk,hr,⟨b,hb,nb,rb⟩,a,dk,ar⟩ := residue_exists w hp.1 hd nd
  have pr := residue_symm (residue_add_multiple w hr hd nd hk dk (an_swap w ar))
  obtain ⟨h,kk,hh⟩ := count_class_double w two three four hk dk
  have ch := count_add w hk hk kk
  obtain ⟨c,hc,cb⟩ := (rc_cases hb).resolve_left nb
  have g := (an_group w).reversible.toProbeSum
  obtain ⟨s,rc⟩ := g.total r c
  have sm := rc_injective w ((rc_add_step w cb rc).mp rb) four am_refl
  have rm : Within Q e o r m := ⟨c,hc,(ag_rows w am_refl am_refl sm).mp rc⟩
  rcases odd_upper w three rm with rn|same
  · rcases odd_upper w two rn with re|same
    · rcases odd_upper w (g.zero (ra_origin w) e).1 re with ⟨v,hv,rv⟩|same
      · have ro := (ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hv) rv).1
        have ap := (rc_add_zero w ro).mp ar
        exact .inl (.inl (count_prime_even w hp two ch ((ag_rows w am_refl am_refl ap).mp hh)))
      exact .inl (.inr (residue_trans w hd pr (residue_of_row w hd nd hr same)))
    obtain ⟨t,he⟩ := g.total h e
    have tt := raq_medial w hh two he he ((ag_rows w am_refl same am_refl).mp ar)
    exact .inl (.inl (count_prime_even w hp two (rc_succ ch he) tt))
  exact .inr (residue_trans w hd pr (residue_of_row w hd nd hr same))

/-- Two has the root one. For a prime 4k+1, pairing in the lower half
    gives a root of minus one. -/
theorem count_prime_root_classes (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e n)
    (three : IntrinsicSum Q n e m) (four : IntrinsicSum Q m e d)
    (cl : SameRow Q p n ∨ CongruentCount Q e o d p e) : TurnRoot Q e o p := by
  rcases cl with pn|pe
  · exact ⟨e,e,p,count_one w,am_one_left,(ag_rows w am_refl am_refl (am_rev pn)).mp two,
      cd_self w hp.1⟩
  have hn := rc_succ (count_one w) two
  have hm := rc_succ hn three
  have ed : Smaller Q e o e d := ⟨m,hm,roc_live w hn three,an_swap w four⟩
  obtain ⟨k,a,hk,dk,ae⟩ :=
    (count_class_quotient w (rc_succ hm four) (roc_live w hm four) (count_one w) ed).mp pe
  obtain ⟨h,kk,hh⟩ := count_class_double w two three four hk dk
  exact count_root_one_mod_four w hp hk kk hh ae

/-- The prime case of the two-squares theorem, expressed by residues
    of counting rows. The statement has no orientation parameter. -/
theorem count_prime_squares_iff (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e n)
    (three : IntrinsicSum Q n e m) (four : IntrinsicSum Q m e d) :
    SignedSquares Q e o p ↔ SameRow Q p n ∨ CongruentCount Q e o d p e := by
  constructor
  · intro sq
    exact (count_prime_classes w hp two three four).resolve_right
      (signed_squares_not_three w two three four sq)
  intro cl
  obtain ⟨i,hi⟩ := turn_exists w
  exact root_signed_squares w hi hp (count_prime_root_classes w hp two three four cl)

theorem count_prime_root_iff (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e n)
    (three : IntrinsicSum Q n e m) (four : IntrinsicSum Q m e d) :
    TurnRoot Q e o p ↔ SameRow Q p n ∨ CongruentCount Q e o d p e := by
  obtain ⟨i,hi⟩ := turn_exists w
  exact (root_iff_squares w hi hp).trans (count_prime_squares_iff w hp two three four)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n : X}

/-- Starting at the unit, multiply by each successive count. Every nonzero
    count up to the current bound divides the resulting nonzero count. -/
theorem count_common_multiple (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n) :
    ∃ m, rc_count Q e o m ∧ (¬ SameRow Q m o) ∧
      ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d n → CountDvd Q e o d m := by
  refine rc_induct hn (fun a => ∃ m, rc_count Q e o m ∧ (¬ SameRow Q m o) ∧
    ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d a → CountDvd Q e o d m) ?_ ?_
  · intro a ao
    refine ⟨e,count_one w,am_one_live w,?_⟩
    rintro d hd nd ⟨v,hv,dv⟩
    have sum := (ag_rows w am_refl am_refl ao).mp dv
    exact (nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hv) sum).1).elim
  rintro a b ha ⟨m,hm,nm,prev⟩ ab
  have hb := rc_succ ha ab
  obtain ⟨t,ht,bm⟩ := cd_mul w hb hm
  refine ⟨t,ht,fun eq => ((am_zero w bm).mp eq).elim (roc_live w ha ab) nm,?_⟩
  rintro d hd nd ⟨v,hv,dv⟩
  rcases rc_cases hv with vo|⟨c,hc,cv⟩
  · have db := (rc_add_zero w vo).mp dv
    exact ⟨m,hm,am_move w bm (am_rev db) am_refl am_refl⟩
  obtain ⟨y,dc⟩ := (an_group w).reversible.toProbeSum.total d c
  have ya := rc_injective w ((rc_add_step w cv dc).mp dv) ab am_refl
  have bound : Within Q e o d a := ⟨c,hc,(ag_rows w am_refl am_refl ya).mp dc⟩
  exact cd_trans w (prev d hd nd bound) ⟨b,hb,aq_comm w bm (cd_axis w hm)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t x y z : X}

def CountEven (Q : X → X → Prop) (e o n : X) : Prop :=
  ∃ k, rc_count Q e o k ∧ IntrinsicSum Q k k n

/-- Test the multiplicities of primes in the residue class m modulo d.
    In the two-squares criterion m is three and d is four. -/
def EvenMultiplicities (Q : X → X → Prop) (e o m d x : X) : Prop :=
  ∀ p j, CountPrime Q e o p → CongruentCount Q e o d p m →
    CountMultiplicity Q e o p x j → CountEven Q e o j

/-- A sum of equal counts cannot be the unit. -/
theorem even_predecessor_live (w : rw_marked Q e o f M D P)
    (je : IntrinsicSum Q j e k) (even : CountEven Q e o k) : ¬ SameRow Q j o := by
  intro jo
  have ke := am_rev ((rc_add_zero w jo).mp (an_swap w je))
  obtain ⟨r,hr,rr⟩ := even
  rcases count_partition w hr hr ((ag_rows w am_refl am_refl ke).mp rr) with ⟨ro,re⟩|⟨re,ro⟩
  · exact am_one_live w (am_trans (am_rev re) ro)
  exact am_one_live w (am_trans (am_rev re) ro)

/-- Adding two is the same as adding one to both summands. In reverse,
    a doubled count with two predecessors has a nonzero half. -/
theorem even_two_steps (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (je : IntrinsicSum Q j e k) (ke : IntrinsicSum Q k e l) :
    CountEven Q e o j ↔ CountEven Q e o l := by
  have g := an_group w
  have plus := g.reversible.toProbeSum.total
  obtain ⟨n,two⟩ := plus e e
  have jn := az_rotate w je two ke
  constructor
  · rintro ⟨r,hr,rr⟩
    obtain ⟨s,re⟩ := plus r e
    exact ⟨s,rc_succ hr re,raq_medial w rr two re re jn⟩
  rintro ⟨s,hs,ss⟩
  have ns : ¬ SameRow Q s o := fun so => roc_live w (rc_succ hj je) ke
    (am_trans (am_rev ((rc_add_zero w so).mp ss)) so)
  obtain ⟨r,hr,re⟩ := (rc_cases hs).resolve_left ns
  obtain ⟨a,rr⟩ := plus r r
  obtain ⟨b,an'⟩ := plus a n
  have bl := g.single (raq_medial w rr two re re an') ss
  have aj := g.cancel (an_swap w an') (an_swap w jn) bl
  exact ⟨r,hr,(ag_rows w am_refl am_refl aj).mp rr⟩

/-- Removing two copies of a prime decreases a positive product. -/
theorem norm_pair_drop (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hb : rc_count Q e o b) (nx : ¬ SameRow Q x o)
    (pb : am_mul Q e o p b a) (pa : am_mul Q e o p a x) :
    Smaller Q e o b x := by
  obtain ⟨s,hs,pp⟩ := cd_mul w hp.1 hp.1
  have se : ¬ SameRow Q s e := fun h =>
    hp.2.2.1 (factor_one w hp.1 hp.1 (am_move w pp am_refl am_refl h)).1
  exact cd_drop w hb hs nx (aq_comm w (am_compose w pp pb pa) (cd_axis w hb)) se

/-- A tested prime dividing the count has at least two occurrences.
    Otherwise its multiplicity would be the unit. -/
theorem even_multiplicities_repeat (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pm : CongruentCount Q e o d p m)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (pa : am_mul Q e o p a x) (test : EvenMultiplicities Q e o m d x) :
    CountDvd Q e o p a := by
  obtain ⟨j,tj⟩ := tally_exists w (hit_weight w p) ha na
  obtain ⟨k,je⟩ := (an_group w).reversible.toProbeSum.total j e
  have hit : PrimeHit Q e o p p e := .inl ⟨am_refl,am_refl⟩
  have even := test p k hp pm (tally_push w hp hit tj pa je)
  exact (multiplicity_support w hp tj).mpr (even_predecessor_live w je even)

/-- Removing a pair subtracts two hits at its own row and no hits
    at every other row, preserving all the parity constraints. -/
theorem even_multiplicities_pair (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pb : am_mul Q e o p b a)
    (pa : am_mul Q e o p a x) (test : EvenMultiplicities Q e o m d x) :
    EvenMultiplicities Q e o m d b := by
  intro q j hq qm tj
  rcases hs_row_cases w p q with pq|no
  · have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨k,je⟩ := plus j e
    obtain ⟨l,ke⟩ := plus k e
    have hit : PrimeHit Q e o q p e := .inl ⟨pq,am_refl⟩
    have tl := tally_push w hp hit (tally_push w hp hit tj pb je) pa ke
    exact (even_two_steps w (tally_output w (hit_weight w q) tj) je ke).mpr (test q l hq qm tl)
  have hit : PrimeHit Q e o q p o := .inr ⟨no,am_refl⟩
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) j).2
  exact test q j hq qm (tally_push w hp hit (tally_push w hp hit tj pb zero) pa zero)

end

#print axioms CountPartner
#print axioms partner_band_bounds
#print axioms partner_coprime
#print axioms partner_fold
#print axioms partner_above
#print axioms partner_total
#print axioms pairing_below
#print axioms pairing_live
#print axioms pairing_sum_small
#print axioms pairing_mixed
#print axioms pairing_negative_step
#print axioms pairing_symm
#print axioms pairing_single
#print axioms count_root_one_mod_four
#print axioms count_class_quotient
#print axioms count_class_double
#print axioms count_prime_even
#print axioms count_prime_classes
#print axioms count_prime_root_classes
#print axioms count_prime_squares_iff
#print axioms count_prime_root_iff
#print axioms count_common_multiple
#print axioms CountEven
#print axioms EvenMultiplicities
#print axioms even_predecessor_live
#print axioms even_two_steps
#print axioms norm_pair_drop
#print axioms even_multiplicities_repeat
#print axioms even_multiplicities_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
