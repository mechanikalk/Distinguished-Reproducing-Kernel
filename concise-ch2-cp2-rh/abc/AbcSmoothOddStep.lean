import AbcSmooth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f x d i t j y l v a b : X}

/-- If x² = 1 + b, each advance of the odd exponent by two adds
    b times the previous power. The first power starts at x. -/
theorem abc_smooth_odd_gap (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a)
    (hb : rc_count Q e o b) (eb : IntrinsicSum Q e b a)
    (hi : rc_count Q e o i) (ii : IntrinsicSum Q i i t)
    (tj : IntrinsicSum Q t e j) (xj : rpow_at Q e o x j y) :
    ∃ g, rc_count Q e o g ∧ IntrinsicSum Q x g y ∧ CountDvd Q e o b g := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  refine rc_induct hi (fun r => ∀ s k z, IntrinsicSum Q r r s → IntrinsicSum Q s e k →
    rpow_at Q e o x k z →
    ∃ g, rc_count Q e o g ∧ IntrinsicSum Q x g z ∧ CountDvd Q e o b g)
    ?_ ?_ t j y ii tj xj
  · intro r ro s k z rr sk xk
    have so := am_trans (am_rev ((rc_add_zero w ro).mp rr)) ro
    have ek := (rc_add_zero w so).mp (an_swap w sk)
    have xz := rpow_congr w (rpow_one w (cd_axis w hx)) xk am_refl ek
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xz,cd_zero w hb am_refl⟩
  intro r R hr prev rR s k z RR sk xk
  obtain ⟨q,rr⟩ := plus r r
  obtain ⟨p,qp⟩ := plus q e
  obtain ⟨D',two⟩ := plus e e
  have ps := (rc_add_step w two qp).mp (raq_medial w rR rR rr two RR)
  have hp := rc_succ (count_add w hr hr rr) qp
  obtain ⟨u,_,xp,_⟩ := rpow_total w (cd_axis w hx) hp
  have hu := abc_power_count w hx xp
  obtain ⟨g,hg,xg,bg⟩ := prev q p u rr qp xp
  obtain ⟨m,_,xu⟩ := cd_mul w hx hu
  have xm := (rpow_step w (rpow_succ xp ps xu) sk).mp xk
  have au := am_compose w xx xu xm
  obtain ⟨h,hh,bu⟩ := cd_mul w hb hu
  have uh := ad_right w law eb am_one_left bu au
  obtain ⟨G,gh⟩ := plus g h
  exact ⟨G,count_add w hg hh gh,az_rotate w xg gh uh,cd_add w bg ⟨u,hu,bu⟩ gh⟩

/-- Both neighbors of an odd count are even. Either neighbor l
    therefore contributes a divisor 2l of the gap from x to x^(2i+1). -/
theorem abc_smooth_odd_step (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (two : IntrinsicSum Q e e d)
    (odd : ¬ CountDvd Q e o d x) (hi : rc_count Q e o i)
    (ii : IntrinsicSum Q i i t) (tj : IntrinsicSum Q t e j)
    (xj : rpow_at Q e o x j y) (hL : rc_count Q e o l)
    (adj : IntrinsicSum Q x e l ∨ IntrinsicSum Q e l x)
    (dl : am_mul Q e o d l v) :
    ∃ g, rc_count Q e o g ∧ IntrinsicSum Q x g y ∧ CountDvd Q e o v g := by
  have hd := rc_succ (count_one w) two
  have parity : CountDvd Q e o d x ∨
      ∃ t, CountDvd Q e o d t ∧ IntrinsicSum Q t e x := by
    refine rc_induct hx (fun y => CountDvd Q e o d y ∨
      ∃ t, CountDvd Q e o d t ∧ IntrinsicSum Q t e y) ?_ ?_
    · exact fun _ yo => .inl (cd_zero w hd yo)
    intro y z _ ih ye
    rcases ih with dy|⟨t,dt,te⟩
    · exact .inr ⟨y,dy,ye⟩
    exact .inl (cd_add w dt (cd_self w hd) (az_rotate w te two ye))
  obtain ⟨p,⟨u,hu,du⟩,pe⟩ := parity.resolve_left odd
  have dp : CountDvd Q e o d p := ⟨u,hu,du⟩
  have hp := count_mul w hd hu du
  obtain ⟨q,xe⟩ := (an_group w).reversible.toProbeSum.total x e
  have hq := rc_succ hx xe
  have dq := cd_add w dp (cd_self w hd) (az_rotate w pe two xe)
  obtain ⟨b,hb,pq⟩ := cd_mul w hp hq
  obtain ⟨a,_,xx⟩ := cd_mul w hx hx
  have eb := abc_square_difference w (count_one w) hx (an_swap w pe)
    (an_swap w xe) am_one_left xx pq
  have vb : CountDvd Q e o v b := by
    rcases adj with xl|lx
    · have lq := (an_group w).single xl xe
      exact abc_dvd_product w dp (cd_move w (cd_self w hL) am_refl lq) dl pq
    have lp := rc_injective w (an_swap w lx) pe am_refl
    exact abc_dvd_product w dq (cd_move w (cd_self w hL) am_refl lp) dl
      (aq_comm w pq (cd_axis w hq))
  obtain ⟨g,hg,xg,bg⟩ := abc_smooth_odd_gap w hx xx hb eb hi ii tj xj
  exact ⟨g,hg,xg,cd_trans w vb bg⟩

#print axioms abc_smooth_odd_gap
#print axioms abc_smooth_odd_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
