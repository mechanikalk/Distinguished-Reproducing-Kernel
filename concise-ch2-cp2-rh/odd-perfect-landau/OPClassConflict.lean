import OPClassForced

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

/-- Generate both readings for every positive even base and exponent
    r = 8·2^k. All primes are in class one modulo 4r. No positive
    quotient by this modulus can pass the interval comparison. -/
theorem op_class_conflict (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (da : CountDvd Q e o d a)
    (hk : rc_count Q e o k) :
    ∃ b j i r m x c n, rpow_at Q e o d k b ∧ am_mul Q e o d b j ∧
      am_mul Q e o d j i ∧ am_mul Q e o d i r ∧ am_mul Q e o l r m ∧
      rpow_at Q e o a r x ∧ am_mul Q e o x x c ∧ IntrinsicSum Q c e n ∧
      CountDvd Q e o m x ∧ (∃ p, CountPrime Q e o p ∧ CountDvd Q e o p n) ∧
      (∀ p, CountPrime Q e o p → CountDvd Q e o p n → CongruentCount Q e o m p e) ∧
      ∀ v u, rc_count Q e o v → am_mul Q e o m v x → am_mul Q e o v v u →
        CountDvd Q e o m u ∧
        ∀ z g q y h s f', IntrinsicSum Q m e z → rc_count Q e o g →
          IntrinsicSum Q g e q → am_mul Q e o g z y → Within Q e o y u →
          am_mul Q e o q q h → am_mul Q e o q m s → IntrinsicSum Q u h f' →
          ¬ Within Q e o f' s := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,_,pow,_⟩ := rpow_total w (cd_axis w hd) hk
  have hb := op_period_power_count w hd pow
  obtain ⟨j,hj,db⟩ := cd_mul w hd hb
  obtain ⟨i,hi,dj⟩ := cd_mul w hd hj
  obtain ⟨r,hr,di⟩ := cd_mul w hd hi
  obtain ⟨m,hm,lr⟩ := cd_mul w hl hr
  obtain ⟨x,_,ax,_⟩ := rpow_total w (cd_axis w ha) hr
  have hx := op_period_power_count w ha ax
  have nx : ¬ SameRow Q x o :=
    rpow_induct ax (fun _ u => ¬ SameRow Q u o)
      (fun _ _ _ ue uo => am_one_live w (am_trans (am_rev ue) uo))
      (fun _ _ _ _ _ nu _ au => aq_live w au na nu)
  obtain ⟨c,hc,xx⟩ := cd_mul w hx hx
  obtain ⟨n,ce⟩ := plus c e
  have ne : ¬ SameRow Q n e := fun eq => aq_live w xx nx nx
    (rc_injective w ce ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  obtain ⟨mx,force⟩ := op_class_forced w two three four ha da pow db dj di ax lr
  refine ⟨b,j,i,r,m,x,c,n,pow,db,dj,di,lr,ax,xx,ce,mx,
    count_prime_factor w (rc_succ hc ce) (roc_live w hc ce) ne,?_,?_⟩
  · intro p hp pn
    have dl : CountDvd Q e o d l := ⟨d,hd,op_four w two three four⟩
    have dx := cd_trans w (cd_trans w dl ⟨r,hr,lr⟩) mx
    have odd : ¬ CountDvd Q e o d p := by
      intro dp
      obtain ⟨v,hv,dv⟩ := cd_diff w hd (count_one w) (cd_trans w dx ⟨x,hx,xx⟩) (cd_trans w dp pn) ce
      exact am_one_live w (rc_injective w two
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hv dv).1)
    obtain ⟨a',ka⟩ := plus k e
    obtain ⟨b',ab⟩ := plus a' e
    obtain ⟨c',bc⟩ := plus b' e
    have power := rpow_succ (rpow_succ (rpow_succ pow ka db) ab dj) bc di
    exact op_power_class w two three four hp odd ha power ax xx ce pn lr
  intro v u hv mv vv
  have nm : ¬ SameRow Q m o := fun mo => nx ((am_zero w mv).mpr (.inl mo))
  have nv : ¬ SameRow Q v o := fun vo => nx ((am_zero w mv).mpr (.inr vo))
  have mu := force v u hv mv vv
  exact ⟨mu,fun _ _ _ _ _ _ _ => op_class_multiple w hm nm (aq_live w vv nv nv) mu⟩

#print axioms op_class_conflict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
