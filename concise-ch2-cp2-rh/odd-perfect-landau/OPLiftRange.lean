import OPLiftFactor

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

/-- The lift forces N(x) = p·m with m = 1 + p·y. The cofactor m
    is an odd divisor of N(x), so four divides y. -/
theorem op_lift_range_factor (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : rc_count Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pd : IntrinsicSum Q p d g) (pp : am_mul Q e o p p q)
    (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x) (gh : am_mul Q e o g h z)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e s)
    (qs : CountDvd Q e o q s) :
    ∃ m n y, rc_count Q e o m ∧ rc_count Q e o n ∧ rc_count Q e o y ∧
      am_mul Q e o p m b ∧ IntrinsicSum Q n e m ∧ am_mul Q e o p y n ∧
      CountDvd Q e o l y := by
  have law := an_group w
  have hd := rc_succ (count_one w) two
  have np : ¬ SameRow Q p o := fun po => odd (cd_zero w hd po)
  have hx := count_add w hh hh dbl
  have ha := count_mul w hx hx xx
  have nb := roc_live w ha ae
  obtain ⟨j,v,pa,bj,eq⟩ := op_lift_gap w two hp pd pp hh dbl gh xx ae zz ce
  have qv := eq.mp qs
  have pb := cd_diff w hp (rc_succ ha ae) (show CountDvd Q e o p j from ⟨a,ha,pa⟩)
    (cd_trans w ⟨p,hp,pp⟩ qv) (an_swap w bj)
  obtain ⟨m,hm,pm⟩ := id pb
  obtain ⟨r,mr⟩ := law.reversible.toProbeSum.total m a
  obtain ⟨u,pr,_⟩ := am_total w (cd_axis w hp) r
  have uv := law.single (ag_distrib w mr pm pa pr) bj
  have div := op_unscale w np hp pp (am_move w pr am_refl am_refl uv) qv
  have nm : ¬ SameRow Q m o := fun mo => nb ((am_zero w pm).mpr (.inr mo))
  obtain ⟨n,hn,ne⟩ := (rc_cases hm).resolve_left nm
  have br := an_swap w (az_rotate w ne (an_swap w ae) mr)
  obtain ⟨y,hy,py⟩ := cd_diff w hp hn pb div br
  have prime : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
      (law.reversible.toProbeSum.zero (ra_origin w) e).1 de),fun _ _ hi hj => factor_two w hi hj two⟩
  have mb : CountDvd Q e o m b := ⟨p,hp,aq_comm w pm (cd_axis w hm)⟩
  have om : ¬ CountDvd Q e o d m := by
    intro dm
    have dx : CountDvd Q e o d x := ⟨h,hh,(ri_double w two).mpr dbl⟩
    obtain ⟨k,hk,dk⟩ := cd_diff w hd (count_one w) (cd_trans w dx ⟨x,hx,xx⟩)
      (cd_trans w dm mb) ae
    exact prime.2.2.1 (factor_one w hd hk dk).1
  have me := op_odd_divisor_class w two three four hm om ⟨x,a,b,hx,xx,ae,mb⟩
  have hl := rc_succ (rc_succ hd three) four
  have ln := residue_gap_dvd w hl hn (an_swap w ne) (residue_symm me)
  have dl := rpow_succ (rpow_one w (cd_axis w hd)) two (op_four w two three four)
  exact ⟨m,n,y,hm,hn,hy,pm,ne,py,op_power_cancel w prime dl hp hy odd py ln⟩

/-- For odd p greater than one, every lift with N(x) different
    from p satisfies (2p)² ≤ p²·y < x², hence 2p < x. -/
theorem op_lift_range (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : rc_count Q e o p) (ne : ¬ SameRow Q p e) (odd : ¬ CountDvd Q e o d p)
    (pd : IntrinsicSum Q p d g) (pp : am_mul Q e o p p q)
    (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x) (gh : am_mul Q e o g h z)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e s)
    (twice : IntrinsicSum Q p p r) (qs : CountDvd Q e o q s) :
    SameRow Q b p ∨ Smaller Q e o r x := by
  obtain ⟨m,n,y,_,hn,hy,pm,en,py,ly⟩ :=
    op_lift_range_factor w two three four hp odd pd pp hh dbl gh xx ae zz ce qs
  rcases hs_row_cases w y o with yo|ny
  · have no' := (am_zero w py).mpr (.inr yo)
    have em := (rc_add_zero w no').mp (an_swap w en)
    exact .inl (am_congr w pm (am_one_right w (cd_axis w hp)) am_refl (am_rev em))
  have law := an_group w
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  have np : ¬ SameRow Q p o := fun po => odd (cd_zero w hd po)
  have hx := count_add w hh hh dbl
  have hr := count_add w hp hp twice
  have hq := count_mul w hp hp pp
  obtain ⟨u,hu,ue⟩ := (rc_cases hp).resolve_left np
  have nu : ¬ SameRow Q u o := fun uo => ne (am_rev ((rc_add_zero w uo).mp (an_swap w ue)))
  obtain ⟨v,_,pn⟩ := cd_mul w hp hn
  have vp := ag_distrib w en pn (am_one_right w (cd_axis w hp)) pm
  obtain ⟨j,vu⟩ := law.reversible.toProbeSum.total v u
  have ja := rc_injective w ((rc_add_step w ue vu).mp vp) ae am_refl
  have va : Smaller Q e o v a := ⟨u,hu,nu,(ag_rows w am_refl am_refl ja).mp vu⟩
  have dp := (ri_double w two).mpr twice
  obtain ⟨i,_,lq⟩ := cd_mul w hl hq
  have rr := aq_quad w (op_four w two three four) pp dp dp lq
  have qy := am_compose w pp py pn
  have iv := op_within_mul w hq (divisor_within w hl ny ly) (aq_comm w lq (cd_axis w hq)) qy
  refine .inr ((op_bound w hx hr).resolve_left ?_)
  intro xr
  obtain ⟨k,_,rx⟩ := cd_mul w hr hx
  have ai := op_target_bound w hx xr xx rx (op_within_mul w hr xr rx rr)
  exact read_no_back w va (within_trans w ai iv)

/-- Below p² the linear lift z=(p+2)h is a root modulo p²
    exactly when the original norm at 2h is p. -/
theorem op_lift_range_below (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : rc_count Q e o p) (ne : ¬ SameRow Q p e) (odd : ¬ CountDvd Q e o d p)
    (pd : IntrinsicSum Q p d g) (pp : am_mul Q e o p p q)
    (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x) (gh : am_mul Q e o g h z)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e s)
    (zq : Smaller Q e o z q) : CountDvd Q e o q s ↔ SameRow Q b p := by
  have law := an_group w
  constructor
  · intro qs
    obtain ⟨r,twice⟩ := law.reversible.toProbeSum.total p p
    apply (op_lift_range w two three four hp ne odd pd pp hh dbl gh xx ae zz ce twice qs).resolve_right
    intro rx
    have dh := (ri_double w two).mpr dbl
    have dp := (ri_double w two).mpr twice
    have ph : Within Q e o p h := by
      apply (op_bound w hp hh).resolve_right
      rintro ⟨v,hv,_,hv'⟩
      exact read_no_back w rx (op_within_mul w (rc_succ (count_one w) two) ⟨v,hv,hv'⟩ dh dp)
    obtain ⟨i,_,pi⟩ := cd_mul w hp hh
    have ix := ad_right w law pd pi dh gh
    exact read_no_back w zq (within_trans w (op_within_mul w hp ph pp pi)
      ⟨x,count_add w hh hh dbl,ix⟩)
  intro bp
  obtain ⟨j,v,pa,bj,eq⟩ := op_lift_gap w two hp pd pp hh dbl gh xx ae zz ce
  have ap := (ag_rows w am_refl am_refl bp).mp ae
  have jp := ag_distrib w ap pa (am_one_right w (cd_axis w hp)) pp
  have vq := law.single ((ag_rows w am_refl bp am_refl).mp (an_swap w bj)) jp
  exact eq.mpr (cd_move w (cd_self w (count_mul w hp hp pp)) am_refl (am_rev vq))

#print axioms op_lift_range_factor
#print axioms op_lift_range
#print axioms op_lift_range_below
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
