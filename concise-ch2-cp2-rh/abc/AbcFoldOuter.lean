import AbcLiftLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c h l n r u v A B Z : X}

/-- The difference and sum of b and a+c are 2a and 2c.
    Their product therefore fills the gap between the two squares. -/
theorem abc_fold_outer_sum (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (sum : IntrinsicSum Q a b c) (two : IntrinsicSum Q e e h)
    (plus : IntrinsicSum Q a c l) (ac : am_mul Q e o a c u)
    (hu : am_mul Q e o h u v) (hv : am_mul Q e o h v A)
    (bb : am_mul Q e o b b B) (ll : am_mul Q e o l l Z) :
    IntrinsicSum Q A B Z := by
  have hc := count_add w ha hb sum
  have hh := rc_succ (count_one w) two
  obtain ⟨x,_,hx⟩ := cd_mul w hh ha
  obtain ⟨y,_,hy⟩ := cd_mul w hh hc
  obtain ⟨d,_,hd⟩ := cd_mul w hh hh
  have bx := az_rotate w (an_swap w sum) ((ri_double w two).mp hx) (an_swap w plus)
  have bl := az_rotate w (an_swap w sum) plus ((ri_double w two).mp hy)
  have xy := aq_quad w hd ac hx hy (am_compose w hd hu hv)
  exact an_swap w (abc_square_difference w hb (count_add w ha hc plus) bx bl bb ll xy)

/-- For an odd gap the two new summands are coprime. They retain every
    original prime, including two. Only a+c can contribute new primes. -/
theorem abc_fold_outer (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e h)
    (odd : ¬ CountDvd Q e o h b) :
    ∃ l A B Z m s R u v, IntrinsicSum Q a c l ∧ am_mul Q e o a c u ∧
      am_mul Q e o h u v ∧ am_mul Q e o h v A ∧ am_mul Q e o b b B ∧
      am_mul Q e o l l Z ∧ AbcPoint Q e o A B Z m s ∧ am_mul Q e o r l R ∧
      Within Q e o s R ∧ CountDvd Q e o h A ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p n →
        CountDvd Q e o p A ∨ CountDvd Q e o p B := by
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  have hn := abc_two_hits w point two
  have prime := abc_leg_two_prime w two
  obtain ⟨ha,hb,na,nb,cop,sum,⟨t,ab,tc⟩,rad⟩ := point
  obtain ⟨l,plus⟩ := (an_group w).reversible.toProbeSum.total a c
  have hl := count_add w ha hc plus
  have nl := abc_add_live w ha hc na plus
  obtain ⟨u,cu,ac⟩ := cd_mul w ha hc
  obtain ⟨v,cv,hu⟩ := cd_mul w prime.1 cu
  obtain ⟨A,cA,hv⟩ := cd_mul w prime.1 cv
  obtain ⟨B,cB,bb⟩ := cd_mul w hb hb
  obtain ⟨Z,cZ,ll⟩ := cd_mul w hl hl
  obtain ⟨R,cR,rl⟩ := cd_mul w hr hl
  have nA := aq_live w hv prime.2.1 (aq_live w hu prime.2.1 (aq_live w ac na nc))
  have nB := aq_live w bb nb nb
  have join := abc_fold_outer_sum w ha hb sum two plus ac hu hv bb ll
  have left {p : X} (hp : CountPrime Q e o p) (pA : CountDvd Q e o p A) :
      CountDvd Q e o p h ∨ CountDvd Q e o p a ∨ CountDvd Q e o p c := by
    rcases count_euclid w hp prime.1 cv hv pA with ph|pv
    · exact .inl ph
    rcases count_euclid w hp prime.1 cu hu pv with ph|pu
    · exact .inl ph
    exact .inr (count_euclid w hp ha hc ac pu)
  have right {p : X} (hp : CountPrime Q e o p) (pB : CountDvd Q e o p B) :
      CountDvd Q e o p b :=
    (count_euclid w hp hb hb bb pB).elim (fun hit => hit) (fun hit => hit)
  have disjoint : CountCoprime Q e o A B := by
    intro d hd dA dB
    rcases hs_row_cases w d e with de|ne
    · exact de
    have nd : ¬ SameRow Q d o := by
      obtain ⟨j,_,dj⟩ := dB
      exact fun dz => nB ((am_zero w dj).mpr (.inl dz))
    obtain ⟨p,hp,pd⟩ := count_prime_factor w hd nd ne
    have pb := right hp (cd_trans w pd dB)
    rcases left hp (cd_trans w pd dA) with ph|pa|pc
    · exact (odd (cd_move w pb (am_rev (abc_prime_equal w prime hp ph)) am_refl)).elim
    · exact (hp.2.2.1 (cop p hp.1 pa pb)).elim
    exact (hp.2.2.1 ((abc_support_coprime w ha hb sum cop).2 p hp.1 pb pc)).elim
  have old {p : X} (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n) :
      CountDvd Q e o p R :=
    (rad.2 R cR).mp ⟨l,hl,rl⟩ p hp.1 hp.2.1 ((count_image_prime w hp.1 hp.2.1).mp hp) pn
  have sA : AbcSmooth Q e o R A := by
    refine ⟨cA,nA,?_⟩
    intro p hp pA
    refine old hp ?_
    rcases left hp pA with ph|pa|pc
    · exact cd_trans w ph hn
    · exact (abc_support_product w ha hb hc ab tc hp).mpr (.inl pa)
    exact (abc_support_product w ha hb hc ab tc hp).mpr (.inr (.inr pc))
  have sB : AbcSmooth Q e o R B :=
    ⟨cB,nB,fun _ hp pB => old hp ((abc_support_product w ha hb hc ab tc hp).mpr
      (.inr (.inl (right hp pB))))⟩
  have sZ : AbcSmooth Q e o R Z := by
    refine ⟨cZ,aq_live w ll nl nl,?_⟩
    intro p hp pZ
    have pl := (count_euclid w hp hl hl ll pZ).elim (fun hit => hit) (fun hit => hit)
    exact cd_trans w pl ⟨r,hr,aq_comm w rl (cd_axis w hl)⟩
  obtain ⟨m,s,out,sR⟩ := abc_smooth_point w cR sA sB disjoint join sZ
  have bound := divisor_within w out.2.2.2.2.2.2.2.1 (aq_live w rl nr nl) sR
  refine ⟨l,A,B,Z,m,s,R,u,v,plus,ac,hu,hv,bb,ll,out,rl,bound,⟨v,cv,hv⟩,?_⟩
  intro p hp pn
  have uA : CountDvd Q e o u A := cd_trans w (show CountDvd Q e o u v from
    ⟨h,prime.1,aq_comm w hu (cd_axis w cu)⟩) ⟨h,prime.1,aq_comm w hv (cd_axis w cv)⟩
  rcases (abc_support_product w ha hb hc ab tc hp).mp pn with pa|pb|pc
  · exact .inl (cd_trans w (cd_trans w pa ⟨c,hc,ac⟩) uA)
  · exact .inr (cd_trans w pb ⟨b,hb,bb⟩)
  exact .inl (cd_trans w (cd_trans w pc ⟨a,ha,aq_comm w ac (cd_axis w hc)⟩) uA)

#print axioms abc_fold_outer_sum
#print axioms abc_fold_outer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
