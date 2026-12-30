import OPCubeLimit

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

/-- If a^(2^k) is minus one modulo p, every return exponent of
    a is divisible by 2^(k+1). Squaring the base lets us halve
    the two exponents while keeping both power readings fixed. -/
theorem op_power_negative_order (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p)
    (odd : ¬ CountDvd Q e o d p) (ha : rc_count Q e o a)
    (pow2 : rpow_at Q e o d k r) (ax : rpow_at Q e o a r x)
    (xe : IntrinsicSum Q x e y) (py : CountDvd Q e o p y)
    (az : rpow_at Q e o a n z) (ze : CongruentCount Q e o p z e)
    (dr : am_mul Q e o d r v) : CountDvd Q e o v n := by
  have hd := rc_succ (count_one w) two
  have hx := op_period_power_count w ha ax
  have even : ∀ b j i, rpow_at Q e o b j x → rpow_at Q e o b i z → CountDvd Q e o d i := by
    intro b j i bx bz
    obtain ⟨u,_,xu,ue⟩ := op_local_iterate w hp.1 hp.2.1 bz ze bx
    exact op_negate_power w two hp odd hx xe py xu ue
  refine rpow_induct pow2 (fun _ j => ∀ b i l, rc_count Q e o b →
    rpow_at Q e o b j x → rpow_at Q e o b i z → am_mul Q e o d j l →
    CountDvd Q e o l i) ?_ ?_ a n v ha ax az dr
  · intro _ j _ je b i l _ bx bz dj
    have dl := am_congr w (am_one_right w (cd_axis w hd)) dj am_refl (am_rev je)
    exact cd_move w (even b j i bx bz) dl am_refl
  intro _ _ u j old ih _ du b i l hb bx bz dj
  obtain ⟨h,hh,dh⟩ := even b j i bx bz
  obtain ⟨c,hc,bb⟩ := cd_mul w hb hb
  have bc := rpow_succ (rpow_one w (cd_axis w hb)) two bb
  obtain ⟨s,_,cs,_⟩ := rpow_total w (cd_axis w hc) (op_period_power_count w hd old)
  obtain ⟨t,_,ct,_⟩ := rpow_total w (cd_axis w hc) hh
  have sx := rpow_congr w (op_iterated_power w bc cs du) bx am_refl am_refl
  have tz := rpow_congr w (op_iterated_power w bc ct dh) bz am_refl am_refl
  obtain ⟨q,hq,jq⟩ := ih c h j hc (rpow_move w cs am_refl am_refl sx)
    (rpow_move w ct am_refl am_refl tz) du
  exact ⟨q,hq,am_compose w dj jq dh⟩

/-- At x = a^r with r a power of two, an odd prime dividing
    x² + 1 sees the negative unit at exponent 2r. The return at
    the predecessor of p therefore places p in class one modulo 4r. -/
theorem op_power_class (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (hp : CountPrime Q e o p)
    (odd : ¬ CountDvd Q e o d p) (ha : rc_count Q e o a)
    (pow2 : rpow_at Q e o d k r) (ax : rpow_at Q e o a r x)
    (xx : am_mul Q e o x x c) (ae : IntrinsicSum Q c e b)
    (pb : CountDvd Q e o p b) (lr : am_mul Q e o l r m) :
    CongruentCount Q e o m p e := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hr := rpow_count ax
  have nr : ¬ SameRow Q r o :=
    rpow_induct pow2 (fun _ u => ¬ SameRow Q u o)
      (fun _ _ _ ue uo => am_one_live w (am_trans (am_rev ue) uo))
      (fun _ _ _ _ _ nu _ du => aq_live w du nd nu)
  have hx := op_period_power_count w ha ax
  have free : ¬ CountDvd Q e o p a := by
    intro pa
    obtain ⟨i,hi,ie⟩ := (rc_cases hr).resolve_left nr
    obtain ⟨u,_,au,_⟩ := rpow_total w (cd_axis w ha) hi
    have px := cd_trans w pa (show CountDvd Q e o a x from
      ⟨u,op_period_power_count w ha au,(rpow_step w au ie).mp ax⟩)
    have pc := cd_trans w px (show CountDvd Q e o x c from ⟨x,hx,xx⟩)
    obtain ⟨v,hv,pv⟩ := cd_diff w hp.1 one pc pb ae
    exact hp.2.2.1 (factor_one w hp.1 hv pv).1
  obtain ⟨n,hn,ne⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨z,_,az,_⟩ := rpow_total w (cd_axis w ha) hn
  have ze := op_prime_return w hp ne ha free az
  obtain ⟨j,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨i,_,dr⟩ := cd_mul w hd hr
  have ac := rpow_add w ax ax ((ri_double w two).mp dr) xx
  have di := op_reassociate w (op_four w two three four) dr lr
  obtain ⟨v,hv,mv⟩ := op_power_negative_order w two hp odd ha (rpow_succ pow2 ke dr)
    ac ae pb az ze di
  exact residue_symm (residue_add_multiple w one (count_mul w hl hr lr)
    (aq_live w lr (roc_live w ht four) nr) hv mv (an_swap w ne))

#print axioms op_power_negative_order
#print axioms op_power_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
