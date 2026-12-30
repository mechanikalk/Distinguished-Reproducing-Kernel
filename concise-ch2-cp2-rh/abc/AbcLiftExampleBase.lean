import AbcLiftGain

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f h l m p b : X}

/-- For 3 + 8 the radical contains 2 and 3. These cannot exhaust
    its support since neither summand is a unit. The sum leaves
    remainder 4 on division by 7. -/
theorem abc_lift_example_base (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e h) (three : IntrinsicSum Q h e l)
    (six : IntrinsicSum Q l l m) (seven : IntrinsicSum Q m e p)
    (eight : IntrinsicSum Q p e b) (hp : CountPrime Q e o p) :
    ∃ c n r, AbcPoint Q e o l b c n r ∧ Within Q e o p r ∧
      (¬ CountDvd Q e o p c) ∧ (¬ CountDvd Q e o p l) := by
  have ph := abc_leg_two_prime w two
  have pl := count_prime_three w two three
  have hm := count_add w pl.1 pl.1 six
  have hb := rc_succ hp.1 eight
  have mh := az_rotate w seven two eight
  have cop : CountCoprime Q e o l b := by
    intro d hd dl db
    have dh := cd_diff w hd ph.1 (cd_add w dl dl six) db mh
    obtain ⟨x,hx,dx⟩ := cd_diff w hd (count_one w) dh dl three
    exact (factor_one w hd hx dx).1
  obtain ⟨c,n,r,point⟩ := abc_point_exists w pl.1 hb pl.2.1 (roc_live w hp.1 eight) cop
  obtain ⟨hc,_,_,_,hr,nr,rad⟩ := abc_positive w point
  obtain ⟨i,lb,ic⟩ := point.2.2.2.2.2.2.1
  obtain ⟨k,four⟩ := (an_group w).reversible.toProbeSum.total l e
  have hk := rc_succ pl.1 four
  have nk := roc_live w pl.1 four
  have lk := az_rotate w six four seven
  have pk := az_rotate w eight (an_swap w four) (an_swap w point.2.2.2.2.2.1)
  refine ⟨c,n,r,point,?_,?_,?_⟩
  · have read {q : X} (hq : CountPrime Q e o q) (qn : CountDvd Q e o q n) :
        CountDvd Q e o q r :=
      (multiplicity_support w hq ((rad q hq).1 qn)).mpr (am_one_live w)
    have hr' := read ph (abc_two_hits w point two)
    have lr := read pl ((abc_support_product w pl.1 hb hc lb ic pl).mpr (.inl (cd_self w pl.1)))
    have lh : ¬ CountDvd Q e o l h := fun div =>
      read_no_back w ⟨e,count_one w,am_one_live w,three⟩ (divisor_within w pl.1 ph.2.1 div)
    have hl := (ri_double w two).mpr six
    have mr := abc_small_join w pl ph.1 lh hr' lr (aq_comm w hl (cd_axis w pl.1))
    refine (abc_order w hp.1 hr).resolve_right ?_
    intro low
    have rm := count_bound_antisymm w (abc_radix_previous w seven low) (divisor_within w hm nr mr)
    have unit := (abc_smooth_split_data w point two pl fun _ hq qn =>
      count_euclid w hq ph.1 pl.1 hl (cd_move w (read hq qn) am_refl rm)).1
    exact hp.2.1 (rc_injective w eight ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      (unit.resolve_left pl.2.2.1))
  · intro pc
    have div := cd_diff w hp.1 hk (cd_self w hp.1) pc pk
    exact read_no_back w ⟨l,pl.1,pl.2.1,an_swap w lk⟩ (divisor_within w hp.1 nk div)
  intro div
  exact read_no_back w ⟨k,hk,nk,lk⟩ (divisor_within w hp.1 pl.2.1 div)

#print axioms abc_lift_example_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
