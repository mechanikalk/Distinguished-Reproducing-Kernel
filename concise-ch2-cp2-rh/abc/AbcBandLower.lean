import AbcBandMixed
import AbcBandPair
import AbcBandShort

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

variable {H B : X}

/-- A mixed reading at c puts two distinct primes into every
    successful base. The short cofactor forces their product to be c. -/
def AbcBandLower (Q : X → X → Prop) (e o a b c r m d : X) : Prop :=
  ∃ p q, CountPrime Q e o p ∧ CountPrime Q e o q ∧ CountDvd Q e o p c ∧
    CountDvd Q e o q c ∧ Within Q e o q m ∧ Smaller Q e o m p ∧
    (∀ i j, IntrinsicSum Q m e i → am_mul Q e o d i j →
      Within Q e o j r ∧
      (∀ s l, rc_count Q e o s → (¬ SameRow Q s o) → (¬ SameRow Q l o) →
        AbcWindowHit Q e o l a b c s → Within Q e o j s) ∧
      ∀ k, AbcEstimate Q e o c j k e → AbcEstimate Q e o c r k e) ∧
    (∀ i j, am_mul Q e o d d i → am_mul Q e o i m j → Within Q e o c j →
      am_mul Q e o p q c ∧ CountDvd Q e o c r ∧ ∀ k, AbcEstimate Q e o c r k e)

theorem abc_band_divides (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (cr : CountDvd Q e o c r) : AbcEstimate Q e o c r k e := by
  rintro x y z ⟨ck,⟨l,kl,rl⟩,ey⟩
  obtain ⟨v,rv,hv,_,_⟩ := abc_power w hr nr (rpow_count ck)
  have vy := (rpow_step w rv kl).mp rl
  have vz := am_move w vy am_refl am_refl (am_rev (am_congr w ey am_one_left am_refl am_refl))
  have nz := aq_live w ey (am_one_live w) (abc_power_live w hr nr rl)
  exact within_trans w (abc_power_mono w hc hr (divisor_within w hc nr cr) ck rv)
    (divisor_within w hv nz ⟨r,hr,aq_comm w vz (cd_axis w hv)⟩)

theorem abc_band_lower (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hm : rc_count Q e o m)
    (pre : AbcFoldPrefix Q e o m B) (clock : AbcWindow Q e o H t)
    (cH : Within Q e o c H) (bx : rpow_at Q e o B t x)
    (miss : ¬ CountDvd Q e o c x) (off : ¬ CongruentCount Q e o c x e)
    (hd : rc_count Q e o d)
    (floor : ∀ l, CountPrime Q e o l → CountDvd Q e o l c → Within Q e o d l) :
    AbcBandLower Q e o a b c r m d := by
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨p,q,hp,hq,pc,qc,qm,mp⟩ := abc_band_mixed w hc nc hm pre clock cH bx miss off
  have smooth := ((abc_smooth_support w point hr).mp (cd_self w hr)).2.2
  have pr := smooth.2.2 p hp pc
  have qr := smooth.2.2 q hq qc
  refine ⟨p,q,hp,hq,pc,qc,qm,mp,?_,?_⟩
  · intro i j mi di
    have jr := abc_band_pair w hp hq qm mp hd (floor q hq qc) mi di nr pr qr
    refine ⟨jr,?_,fun _ => abc_raise_radical w (count_mul w hd (rc_succ hm mi) di) hr (count_one w) jr⟩
    intro s l hs ns nl hit
    have pass := abc_window_early w point.1 point.2.1 point.2.2.1 point.2.2.2.1
      point.2.2.2.2.2.1 hs nl hit clock cH
    exact within_trans w jr (divisor_within w hr ns (((abc_window_first w clock point cH).2 s hs).mp pass))
  intro i j dd im cj
  have pq := abc_band_short w hc nc hm hp hq pc qc qm mp hd floor dd im cj
  have cr := abc_band_pair_single w hp hq qm mp pr qr c pq
  exact ⟨pq,cr,fun _ => abc_band_divides w hc hr nr cr⟩

#print axioms AbcBandLower
#print axioms abc_band_divides
#print axioms abc_band_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
