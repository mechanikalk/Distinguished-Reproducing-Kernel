import OPPeriodFiveBand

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

-- Adapted from the row comparison in abc/AbcPrimeReturn.lean over the count suppliers.
variable {S T : X → Prop}

theorem op_period_power_count (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a)
    (ax : rpow_at Q e o a k x) : rc_count Q e o x :=
  rpow_induct ax (fun _ t => rc_count Q e o t)
    (fun _ _ _ te => count_move w (count_one w) (am_rev te))
    (fun _ _ _ _ _ ih _ mul => count_mul w ha ih mul)

/-- Compare the products on two equally long bands of rows. When
    x is removed, remove the remainder of ax on the other side.
    Cancellation prevents any other row from losing its image. -/
theorem op_row_action (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (he : IntrinsicSum Q h e p)
    (ha : rc_count Q e o a) (pa : ¬ CountDvd Q e o p a)
    (left : OPRowProduct Q e o S i x) (right : OPRowProduct Q e o T j y)
    (ij : SameRow Q i j) (sx : ∀ r, S r → OPResidueBand Q e o h r)
    (act : ∀ r, S r → ∃ s t, T s ∧ OPResidueBand Q e o h s ∧
      am_mul Q e o a r t ∧ CongruentCount Q e o p t s)
    (am : rpow_at Q e o a i m) (mx : am_mul Q e o m x z) : CongruentCount Q e o p z y := by
  refine op_row_induct left (fun U l v => ∀ (V : X → Prop) j y m z,
    OPRowProduct Q e o V j y → SameRow Q l j →
    (∀ r, U r → OPResidueBand Q e o h r) →
    (∀ r, U r → ∃ s t, V s ∧ OPResidueBand Q e o h s ∧
      am_mul Q e o a r t ∧ CongruentCount Q e o p t s) →
    rpow_at Q e o a l m → am_mul Q e o m v z → CongruentCount Q e o p z y)
    ?_ ?_ T j y m z right ij sx act am mx
  · intro U l v _ lo ve V J Y M' Z rows lJ _ _ aM Mv
    have Ye := op_row_empty w rows (am_trans (am_rev lJ) lo)
    have Me := (rpow_zero_iff w (cd_axis w ha) lo).mp aM
    have Ze := am_congr w Mv am_one_left Me ve
    exact residue_of_row w hp.1 hp.2.1 (count_move w (count_one w) (am_rev Ze))
      (am_trans Ze (am_rev Ye))
  intro U W b l k v X' ub _ del prev ih lk bv V J Y M' Z rows kJ small action aM MX
  obtain ⟨s,t,vs,hs,ab,ts⟩ := action b ub
  obtain ⟨R,L,A,cut,rest,LJ,sA⟩ := op_row_strip w rows vs hs.1
  have lL := rc_injective w lk LJ kJ
  obtain ⟨hl,hv⟩ := op_row_counts w prev
  obtain ⟨r,_,ar,_⟩ := rpow_total w (cd_axis w ha) hl
  obtain ⟨q,_,rv⟩ := cd_mul w (op_period_power_count w ha ar) hv
  have tq := aq_quad w ((rpow_step w ar lk).mp aM) bv ab rv MX
  refine residue_mul w hp.1 hp.2.1 ts (ih R L A r q rest lL
    (fun u wu => small u ((del u).mp wu).1) ?_ ar rv) tq sA
  intro u wu
  obtain ⟨uu,diff⟩ := (del u).mp wu
  obtain ⟨c,d,vc,hc,au,dc⟩ := action u uu
  refine ⟨c,d,(cut c).mpr ⟨vc,?_⟩,hc,au,dc⟩
  intro cs
  have ds := residue_trans w hp.1 dc (residue_of_row w hp.1 hp.2.1 hc.1 cs)
  have dt := residue_trans w hp.1 ds (residue_symm ts)
  have hu := small u uu
  have hb := small b ub
  exact diff (residue_small_eq w hp.1 hu.1 hb.1 (pairing_below w he hu.2.2)
    (pairing_below w he hb.2.2) (op_residue_cancel w hp ha pa hu.1 hb.1 au ab dt))

/-- Each nonzero residue has its original reading after p-1
    multiplications. Only the product on the positive residue band
    is cancelled, and its factors are all strictly below the prime. -/
theorem op_prime_return (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (he : IntrinsicSum Q h e p)
    (ha : rc_count Q e o a) (pa : ¬ CountDvd Q e o p a)
    (am : rpow_at Q e o a h m) : CongruentCount Q e o p m e := by
  obtain ⟨x,prod,avoid⟩ := op_band_product w (rpow_count am)
  have hx := (op_row_counts w prod).2
  have hm := op_period_power_count w ha am
  obtain ⟨z,_,mx⟩ := cd_mul w hm hx
  have zx := op_row_action w hp he ha pa prod prod am_refl (fun _ h => h)
    (by
      intro b hb
      obtain ⟨y,t,hy,at',ty⟩ := op_residue_action w hp he ha pa hb
      exact ⟨y,t,hy,hy,at',ty⟩) am mx
  have ax := cd_axis w hx
  exact op_residue_cancel w hp hx (avoid p hp ⟨e,count_one w,am_one_live w,he⟩)
    hm (count_one w) (aq_comm w mx ax) (am_one_right w ax) zx

#print axioms op_period_power_count
#print axioms op_row_action
#print axioms op_prime_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
