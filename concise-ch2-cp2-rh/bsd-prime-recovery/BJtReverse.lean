import BIcReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- A whole multiplier outside the unit box covers two copies, for
    either sign. Cancel it against the same multiple of the radius. -/
theorem bjt_pull (w : rw_marked Q e o f M D P)
    (ha : Whole Q e o a) (big : ¬ Box Q e o a e)
    (hk : rc_count Q e o k) (hs : rc_count Q e o s) (hn : rc_count Q e o n)
    (hx : Whole Q e o x) (ax : am_mul Q e o a x u) (ss : IntrinsicSum Q s s t)
    (bound : BEBox Q e o k t n u) : BEBox Q e o k s n x := by
  have one := count_one w
  obtain ⟨d,hd,sign⟩ : ∃ d, rc_count Q e o d ∧
      (SameRow Q a d ∨ IntrinsicSum Q d a o) := by
    rcases ha with ha|⟨d,hd,da⟩
    · exact ⟨a,ha,.inl am_refl⟩
    exact ⟨d,hd,.inr da⟩
  obtain ⟨r,hr,nr,er⟩ := (bds_bound w (.inl hd) one).resolve_right
    (fun de => big ⟨d,hd,de,sign⟩)
  have nd : ¬ SameRow Q d o := fun do' => nr
    (ro_proper w (roc_nonnegative w one) (roc_nonnegative w hr)
      ((ag_rows w am_refl am_refl do').mp er)).2
  obtain ⟨j,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have jd := bds_harmonic_add w (bo_inside w) (be_pos w hr nr) two er
  obtain ⟨v,_,ds⟩ := cd_mul w hd hs
  have tv := be_mono w hs jd (aq_comm w ((ri_double w two).mpr ss) (cd_axis w hs))
    (aq_comm w ds (cd_axis w hs))
  obtain ⟨b,hb,nn⟩ := cd_mul w hn hn
  obtain ⟨g,hg,sb⟩ := cd_mul w hs hb
  obtain ⟨q,_,dg⟩ := cd_mul w hd hg
  obtain ⟨m,kx,_⟩ := am_total w (cd_axis w hk) x
  obtain ⟨l,ku,_⟩ := am_total w (cd_axis w hk) u
  have cost := be_read w (be_more w hn tv bound) ku nn (am_compose w ds sb dg)
  have al := packet_commute w kx ax ku
  obtain ⟨i,dm,_⟩ := am_total w (cd_axis w hd) m
  refine ⟨m,b,g,kx,nn,sb,be_drop w hd nd hg (whole_mul w (.inl hk) hx kx) dm dg ?_⟩
  rcases sign with ad|da
  · exact bo_box w (am_congr w al dm ad am_refl) cost
  exact be_neg w (ad_right w (an_group w) (an_swap w da) al dm am_zero_left) cost

/-- If a times the original total differs from p times its stride
    by a thin total, the original total is thin whenever |a| ≥ 2.
    Obtain a first radius by descent on endpoints and then lower
    it successively. No estimate on the original row is assumed. -/
theorem bjt_reverse (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (ha : Whole Q e o a) (big : ¬ Box Q e o a e)
    (rel : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      BOTotal Q e o F n x → BKAt Q e o F n p y → BOTotal Q e o G n z →
      ∃ u v, am_mul Q e o a x u ∧ am_mul Q e o p y v ∧ IntrinsicSum Q z v u)
    (thin : BOThin Q e o G) : BOThin Q e o F := by
  refine (be_after w).mpr ?_
  intro m hm nm
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  obtain ⟨b,two⟩ := plus e e
  have hb := rc_succ one two
  have nb := ri_two_live w two
  obtain ⟨k,hk,bm⟩ := cd_mul w hb hm
  obtain ⟨j,_,pk⟩ := cd_mul w hp.1 hk
  obtain ⟨q,hq,late⟩ := (be_after w).mp thin k hk (aq_live w bm nb nm)
  have stride := bk_stride w data hp.1 hp.2.1
  have tight : ∀ n x r s, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o q n →
      rc_count Q e o r → rc_count Q e o s → Within Q e o b s →
      (SameRow Q r s ∨ IntrinsicSum Q s e r) → BOTotal Q e o F n x →
      (∀ y, BKAt Q e o F n p y → BEBox Q e o j r n y) → BEBox Q e o k s n x := by
    intro n x r s hn nn qn hr hs bs step orig earlier
    obtain ⟨y,atN⟩ := (bo_sum_data w (bo_sum_data w stride)).1 n hn nn
    obtain ⟨z,got⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
    obtain ⟨u,v,ax,py,zv⟩ := rel n x y z hn nn orig atN got
    obtain ⟨l,re⟩ := plus r e
    obtain ⟨t,ss⟩ := plus s s
    have lt : Within Q e o l t := by
      rcases step with rs|se
      · exact bds_harmonic_add w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr rs⟩
          (within_trans w (be_pos w hb nb) bs) re ss
      exact bds_harmonic_add w (bo_inside w) bs (az_rotate w se two re) ss
    have sum := be_add w hk one hr (late n z hn nn qn got)
      (be_factor w hk pk py (earlier y atN)) zv (an_swap w re)
    exact bjt_pull w ha big hk hs hn (bo_signed w (bo_sum_data w data) orig) ax ss
      (be_more w hn lt sum)
  obtain ⟨r,hr,early⟩ := be_prefix w data hk hq
  obtain ⟨s,rb⟩ := plus r b
  have hs := count_add w hr hb rb
  have bs : Within Q e o b s := ⟨r,hr,an_swap w rb⟩
  have start : BEAfter Q e o F k s := by
    refine ⟨o,rc_null am_refl,?_⟩
    intro n x hn _ _ orig
    refine row_count_descent w (fun i => ∀ u, BOTotal Q e o F i u →
      BEBox Q e o k s i u) ?_ hn x orig
    intro i hi ih u read
    rcases hs_row_cases w i o with io|ni
    · exact be_blank w hk hs io read
    obtain ⟨c,hc,ic|qc⟩ := rc_distance w hi hq
    · exact be_more w hi ⟨b,hb,rb⟩ (early i u hi ni ⟨c,hc,ic⟩ read)
    refine tight i u s s hi ni ⟨c,hc,qc⟩ hs hs bs (.inl am_refl) read ?_
    intro y atN
    exact be_stride w data hp.1 hp.2.1 hk hs pk hi ni
      (fun m x hm near => ih m hm (be_earlier w hp.1 hp.2.1 hp.2.2.1 ni hm near) x) atN
  have finish : ∀ t, IntrinsicSum Q r b t → BEAfter Q e o F k t → BEAfter Q e o F k b := by
    refine rc_induct hr (fun i => ∀ t, IntrinsicSum Q i b t →
      BEAfter Q e o F k t → BEAfter Q e o F k b) ?_ ?_
    · rintro i io t ib ⟨v,hv,tail⟩
      have tb := am_rev ((rc_add_zero w io).mp (an_swap w ib))
      exact ⟨v,hv,fun n u hn nn vn obs => be_more w hn
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr tb⟩ (tail n u hn nn vn obs)⟩
    intro i l hi ih il t lb old
    obtain ⟨v,ib⟩ := plus i b
    have ve := (rc_add_step w il (an_swap w ib)).mp (an_swap w lb)
    have hv := count_add w hi hb ib
    have ht := count_add w (rc_succ hi il) hb lb
    obtain ⟨g,hg,high⟩ := be_later w data hp.1 hp.2.1 hk ht pk old
    obtain ⟨d,hd,both⟩ := bb_middle_after w hq hg
    refine ih v ib ⟨d,hd,?_⟩
    intro n u hn nn dn obs
    obtain ⟨qn,gn,_⟩ := both n dn
    exact tight n u t v hn nn qn ht hv ⟨i,hi,an_swap w ib⟩ (.inr ve) obs
      (fun y atN => high n y hn nn gn atN)
  obtain ⟨d,hd,tail⟩ := finish s rb start
  refine ⟨d,hd,?_⟩
  intro n u hn nn dn obs
  exact be_reduce w hb nb hm one hn (bo_signed w (bo_sum_data w data) obs)
    bm (am_one_right w (cd_axis w hb)) (tail n u hn nn dn obs)

#print axioms bjt_pull
#print axioms bjt_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
