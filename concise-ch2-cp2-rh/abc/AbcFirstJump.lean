import AbcFirstLeast
import AbcFirstResidual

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

/-- Split a prefix at its last row. A new selection can test only
    divisibility by that row, independently of the decomposition. -/
theorem abc_first_last (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hc : IntrinsicSum Q h e c) :
    AbcFirstCover Q e o k c u ↔
      AbcFirstCover Q e o k h u ∧ (AbcEarlyHeight Q e o k c → CountDvd Q e o c u) := by
  have ca := rc_succ hh hc
  constructor
  · intro all
    exact ⟨fun i hi ih => all i hi (within_trans w ih ⟨e,count_one w,hc⟩),
      all c ca (abc_within_self w c)⟩
  rintro ⟨prev,last⟩ i hi ic pick
  rcases abc_order w ca hi with ci|lt
  · have eq := count_bound_antisymm w ic ci
    exact cd_move w (last (abc_quiet_move w hi ca eq pick)) (am_rev eq) am_refl
  exact prev i hi (abc_radix_previous w hc lt) pick

/-- For the old generator x and new generator y, the factor q in
    x q = y is determined by a single residual square test. Even a
    newly selected height can give q equal to one. -/
def AbcFirstJump (Q : X → X → Prop) (e o k c x y : X) : Prop :=
  ∃ a g d q, am_mul Q e o x x a ∧ CountGCD Q e o c a g ∧
    rc_count Q e o d ∧ am_mul Q e o g d c ∧
    rc_count Q e o q ∧ (¬ SameRow Q q o) ∧ am_mul Q e o x q y ∧
    ∀ t b, rc_count Q e o t → am_mul Q e o t t b →
      (CountDvd Q e o q t ↔ (AbcEarlyHeight Q e o k c → CountDvd Q e o d b))

theorem abc_first_jump (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hc : IntrinsicSum Q h e c)
    (old : AbcFirstInput Q e o k h x) (next : AbcFirstInput Q e o k c y) :
    AbcFirstJump Q e o k c x y := by
  obtain ⟨q,hq,xq⟩ := abc_first_mono w old next ⟨e,count_one w,hc⟩
  have hx := old.1
  have nx := old.2.1
  have nq : ¬ SameRow Q q o := fun qo => next.2.1 ((am_zero w xq).mpr (.inr qo))
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  have ca := rc_succ hh hc
  obtain ⟨g,gcd⟩ := count_gcd w ca ha
  obtain ⟨d,hd,gd⟩ := gcd.2.1
  refine ⟨a,g,d,q,xx,gcd,hd,gd,hq,nq,xq,?_⟩
  intro t b ht tt
  obtain ⟨v,hv,xt⟩ := cd_mul w hx ht
  obtain ⟨u,_,vv⟩ := cd_mul w hv hv
  have ab := aq_quad w xt xt xx tt vv
  have rest := abc_first_residual w ca (roc_live w hh hc) ha (aq_live w xx nx nx)
    gcd hd gd (count_mul w ht ht tt) ab
  have start := (abc_first_read w vv).mp ((old.2.2 v hv).mpr ⟨t,ht,xt⟩)
  have full := (next.2.2 v hv).symm.trans
    ((abc_first_read w vv).trans (abc_first_last w hh hc))
  constructor
  · intro qt pick
    have yv := abc_dvd_product w (cd_self w hx) qt xq xt
    exact rest.mp ((full.mp yv).2 pick)
  intro test
  exact abc_dvd_cancel w nx xq xt (full.mpr ⟨start,fun pick => rest.mpr (test pick)⟩) hq

#print axioms abc_first_last
#print axioms AbcFirstJump
#print axioms abc_first_jump
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
