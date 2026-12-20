import AbcPerPrime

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

/-- One comparison on a large summand is enough. A divisor x of
    the product supplies distinct primes. If the larger summand is
    at most d^j times their product, use the same multiplier for all
    such sums, regardless of any other factorization. -/
def AbcLargeTerm (Q : X → X → Prop) (e o d k H : X) : Prop :=
  ∀ a b c n r x s j u g, AbcPoint Q e o a b c n r → Within Q e o a b →
    rc_count Q e o x → CountDvd Q e o x n → AbcRadical Q e o x s →
    CountLength Q e o s j → rpow_at Q e o d j u →
    am_mul Q e o u s g → Within Q e o b g → AbcEstimate Q e o c r k H

theorem abc_raise_radical (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (hr : rc_count Q e o r) (hH : rc_count Q e o h)
    (sr : Within Q e o s r) (bound : AbcEstimate Q e o c s k h) :
    AbcEstimate Q e o c r k h := by
  rintro x y z ⟨ck,⟨l,kl,rl⟩,hy⟩
  obtain ⟨p,_,sl,_⟩ := rpow_total w (cd_axis w hs) (rpow_count rl)
  obtain ⟨q,_,hq⟩ := cd_mul w hH (abc_power_count w hs sl)
  exact within_trans w (bound x p q ⟨ck,⟨l,kl,sl⟩,hq⟩)
    (abc_mul_mono w hH (abc_power_count w hr rl) (abc_within_self w h)
      (abc_power_mono w hs hr sr sl rl) hq hy)

theorem abc_divisor_radical (w : rw_marked Q e o f M D P)
    (xn : CountDvd Q e o x n) (xs : AbcRadical Q e o x s) (nr : AbcRadical Q e o n r) :
    CountDvd Q e o s r := by
  refine (xs.2 r nr.1).mpr ?_
  intro p hp np cover px
  exact (nr.2 r nr.1).mp (cd_self w nr.1) p hp np cover (cd_trans w px xn)

theorem abc_large_term (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hk : rc_count Q e o k) :
    ∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧ AbcLargeTerm Q e o d k H := by
  obtain ⟨B,hB,nB,all⟩ := abc_per_prime w hd nd hk
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have ht := rc_succ (count_one w) two
  obtain ⟨m,tk,hm,nm,_⟩ := abc_power w ht (roc_live w (count_one w) two) hk
  obtain ⟨H,hH,mB⟩ := cd_mul w hm hB
  refine ⟨H,hH,aq_live w mB nm nB,?_⟩
  intro a b c n r x s j u g point ab hx xn xs len dj us bg
  obtain ⟨hc,_,_,nn,hr,nr,_⟩ := abc_positive w point
  have nx : ¬ SameRow Q x o := by
    obtain ⟨p,_,xp⟩ := xn
    exact fun xo => nn ((am_zero w xp).mpr (.inl xo))
  have sr := abc_divisor_radical w xn xs point.2.2.2.2.2.2.2
  have hg := count_mul w (abc_power_count w hd dj) xs.1 us
  obtain ⟨q,hq,tg⟩ := cd_mul w ht hg
  have bound := abc_scale_height w hg ht hB xs.1 tg tk mB (all x s j u g hx nx xs len dj us)
  obtain ⟨i,hi,ai⟩ := within_trans w ab bg
  obtain ⟨l,hl,bl⟩ := bg
  obtain ⟨v,il⟩ := (an_group w).reversible.toProbeSum.total i l
  have cq : Within Q e o c q := ⟨v,count_add w hi hl il,
    raq_medial w ai bl point.2.2.2.2.2.1 il ((ri_double w two).mp tg)⟩
  exact abc_raise_radical w xs.1 hr hH (divisor_within w xs.1 nr sr)
    (abc_estimate_lower w hc hq cq bound)

#print axioms AbcLargeTerm
#print axioms abc_raise_radical
#print axioms abc_divisor_radical
#print axioms abc_large_term
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
