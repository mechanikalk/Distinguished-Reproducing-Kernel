import OPFoldBounds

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

/-- Starting from any positive u, the input x=2(2u²+u)² stays
    divisible by u. Three factors account for its entire norm, and
    each lies within x. This also allows repeated factors. -/
theorem op_folded (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) :
    ∃ x a b, rc_count Q e o x ∧ CountDvd Q e o d x ∧ Within Q e o u x ∧
      CountDvd Q e o u x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
      (∃ v h s, rc_count Q e o v ∧ am_mul Q e o d u v ∧ am_mul Q e o v v h ∧
        IntrinsicSum Q h e s ∧ CountDvd Q e o s b) ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p b → Within Q e o p x := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,ha,uu⟩ := cd_mul w hu hu
  obtain ⟨c,aa⟩ := plus a a
  have hc := count_add w ha ha aa
  obtain ⟨t,cu⟩ := plus c u
  have ht := count_add w hc hu cu
  obtain ⟨v,tu⟩ := plus t u
  obtain ⟨r,ve⟩ := plus v e
  have hr := rc_succ (count_add w ht hu tu) ve
  obtain ⟨h,cc⟩ := plus c c
  obtain ⟨s,he⟩ := plus h e
  have hs := rc_succ (count_add w hc hc cc) he
  obtain ⟨l,hl,tt⟩ := cd_mul w ht ht
  obtain ⟨x,ll⟩ := plus l l
  have hx := count_add w hl hl ll
  obtain ⟨j,xe⟩ := plus x e
  obtain ⟨y,tv⟩ := plus t t
  obtain ⟨g,jy⟩ := plus j y
  obtain ⟨i,hi,xx⟩ := cd_mul w hx hx
  obtain ⟨b,ie⟩ := plus i e
  have nb := roc_live w hi ie
  obtain ⟨ux,rx,sx,z,hz,zx,zy⟩ := op_fold_bounds w hu nu uu aa cu tu ve cc he tt ll xe tv
  have zg := op_fold w ht tt ll tv xx ie xe zy jy hz
  have rs := op_fold_split w hu uu aa cu tu ve cc he tt ll xe tv jy
  have ng : ¬ SameRow Q g o := fun go => nb ((am_zero w zg).mpr (.inr go))
  have ua : CountDvd Q e o u a := ⟨u,hu,uu⟩
  have ut := cd_add w (cd_add w ua ua aa) (cd_self w hu) cu
  have ul := cd_trans w ut (show CountDvd Q e o t l from ⟨t,ht,tt⟩)
  have hd := rc_succ (count_one w) two
  obtain ⟨m,_,dl⟩ := cd_mul w hd hl
  have mx := (an_group w).single (ad_right w (an_group w) two am_one_left am_one_left dl) ll
  obtain ⟨w',hw',du⟩ := cd_mul w hd hu
  have uw := ad_right w (an_group w) two am_one_left am_one_left du
  obtain ⟨i',_,wu⟩ := cd_mul w hw' hu
  have wc := am_move w wu am_refl am_refl
    ((an_group w).single (ad_right w (an_group w) uw uu uu wu) aa)
  obtain ⟨v',_,ww⟩ := cd_mul w hw' hw'
  have wh := am_move w ww am_refl am_refl ((an_group w).single (ag_distrib w uw wc wc ww) cc)
  have sg : CountDvd Q e o s g := ⟨r,hr,aq_comm w rs (cd_axis w hs)⟩
  have sb := cd_trans w sg (show CountDvd Q e o g b from
    ⟨z,hz,aq_comm w zg (cd_axis w (count_mul w hr hs rs))⟩)
  refine ⟨x,i,b,hx,⟨l,hl,am_move w dl am_refl am_refl mx⟩,ux,cd_add w ul ul ll,xx,ie,
    ⟨w',h,s,hw',du,wh,he,sb⟩,?_⟩
  intro p hp pb
  rcases count_euclid w hp hz (count_mul w hr hs rs) zg pb with pz|pg
  · have nz : ¬ SameRow Q z o := fun zo => nb ((am_zero w zg).mpr (.inl zo))
    exact within_trans w (divisor_within w hp.1 nz pz) zx
  rcases count_euclid w hp hr hs rs pg with pr|ps
  · have nr : ¬ SameRow Q r o := fun ro => ng ((am_zero w rs).mpr (.inl ro))
    exact within_trans w (divisor_within w hp.1 nr pr) rx
  have ns : ¬ SameRow Q s o := fun so => ng ((am_zero w rs).mpr (.inr so))
  exact within_trans w (divisor_within w hp.1 ns ps) sx

/-- Even beyond any prescribed prime cutoff it is possible to avoid
    every prime through the cutoff and still have no new prime at all. -/
theorem op_avoid_all (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hm : rc_count Q e o m) :
    ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountDvd Q e o d x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ (¬ CountPrime Q e o b) ∧
      (∃ p, CountPrime Q e o p ∧ CountDvd Q e o p b) ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p b →
        Smaller Q e o m p ∧ Within Q e o p x := by
  have g := an_group w
  obtain ⟨j,mj⟩ := g.reversible.toProbeSum.total m e
  have hj := rc_succ hm mj
  obtain ⟨u,hu,nu,all⟩ := count_common_multiple w hj
  obtain ⟨x,a,b,hx,dx,ux,div,xx,ae,_,bound⟩ := op_folded w two hu nu
  have ju := divisor_within w hj nu (all j hj (roc_live w hm mj)
    ⟨o,rc_null am_refl,(g.reversible.toProbeSum.zero (ra_origin w) j).2⟩)
  have mx := (op_bound w hx hm).resolve_left (fun xm =>
    read_no_back w (show Smaller Q e o m j from ⟨e,count_one w,am_one_live w,mj⟩)
      (within_trans w ju (within_trans w ux xm)))
  have nx : ¬ SameRow Q x o := by
    obtain ⟨v,hv,uv⟩ := ux
    intro xo
    exact nu (ro_proper w (roc_nonnegative w hu) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl xo).mp uv)).1
  have na : ¬ SameRow Q a o := fun ao => ((am_zero w xx).mp ao).elim nx nx
  have nb : ¬ SameRow Q b e := fun be => na (rc_injective w ae
    (g.reversible.toProbeSum.zero (ra_origin w) e).1 be)
  have ha := count_mul w hx hx xx
  obtain ⟨q,hq,qb⟩ := count_prime_factor w (rc_succ ha ae) (roc_live w ha ae) nb
  refine ⟨x,a,b,hx,mx,dx,xx,ae,fun prime =>
    (op_sieve w hx nx xx ae).mp prime q hq (bound q hq qb) qb,⟨q,hq,qb⟩,?_⟩
  intro p hp pb
  refine ⟨(op_bound w hp.1 hm).resolve_left ?_,bound p hp pb⟩
  intro pm
  have pu := all p hp.1 hp.2.1 (within_trans w pm ⟨e,count_one w,mj⟩)
  have pa := cd_trans w (cd_trans w pu div) (show CountDvd Q e o x a from ⟨x,hx,xx⟩)
  obtain ⟨k,hk,pk⟩ := cd_diff w hp.1 (count_one w) pa pb ae
  exact hp.2.2.1 (factor_one w hp.1 hk pk).1

#print axioms op_folded
#print axioms op_avoid_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
