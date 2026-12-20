import AbcPrimeReturn
import AbcFreshStep
import AbcNegativeOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a c d h i l p r s t u N : X}

/-- An odd prime dividing the new factor sees 3^(2u) as a negative unit.
    Its return at the predecessor of p forces that predecessor to be
    a multiple of 4u. -/
theorem abc_fresh_prime (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e a)
    (tt : am_mul Q e o a a N) (du : rpow_at Q e o d i u)
    (nu : rpow_at Q e o N u c) (ce : IntrinsicSum Q c e l)
    (dt : am_mul Q e o d t l) (ht : rc_count Q e o t)
    (odd : ¬ CountDvd Q e o d t) (hp : CountPrime Q e o p)
    (pt : CountDvd Q e o p t) (dd : am_mul Q e o d d h) (hu4 : am_mul Q e o h u s) :
    ∃ m, rc_count Q e o m ∧ IntrinsicSum Q m e p ∧ CountDvd Q e o s m := by
  have pd := abc_leg_two_prime w two
  have ha := rc_succ pd.1 three
  have hu := abc_power_count w pd.1 du
  have npd : ¬ CountDvd Q e o p d :=
    fun div => odd (cd_move w pt (am_rev (abc_prime_equal w pd hp div)) am_refl)
  have pl := cd_trans w pt ⟨d,pd.1,aq_comm w dt (cd_axis w ht)⟩
  obtain ⟨v,hv,dv⟩ := cd_mul w pd.1 hu
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  have power := rpow_succ du ij dv
  have ac := abc_power_iterate w (rpow_succ (rpow_one w (cd_axis w ha)) two tt) nu dv
  have npa : ¬ CountDvd Q e o p a := by
    intro pa
    obtain ⟨k,hk,ke⟩ := (rc_cases hv).resolve_left (abc_power_live w pd.1 pd.2.1 power)
    obtain ⟨q,_,aq,_⟩ := rpow_total w (cd_axis w ha) hk
    have pc := cd_trans w pa ⟨q,abc_power_count w ha aq,(rpow_step w aq ke).mp ac⟩
    obtain ⟨b,hb,pb⟩ := cd_diff w hp.1 (count_one w) pc pl ce
    exact hp.2.2.1 (factor_one w hp.1 hb pb).1
  obtain ⟨m,hm,me⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨z,_,az,_⟩ := rpow_total w (cd_axis w ha) hm
  obtain ⟨b,_,db⟩ := cd_mul w pd.1 hv
  have ds := am_move w db am_refl am_refl (am_rev (am_assoc w dd dv hu4 db))
  exact ⟨m,hm,me,abc_negative_order w two hp npd ha power ac ce pl az
    (abc_prime_return w hp me ha npa az) ds⟩

/-- A prime of the nonunit factor lies above s and divides its radical. -/
theorem abc_fresh_lower (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (ne : ¬ SameRow Q t e)
    (rad : AbcRadical Q e o t r) (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (all : ∀ p, CountPrime Q e o p → CountDvd Q e o p t →
      ∃ m, rc_count Q e o m ∧ IntrinsicSum Q m e p ∧ CountDvd Q e o s m) :
    Smaller Q e o s r := by
  obtain ⟨p,hp,pt⟩ := count_prime_factor w ht nt ne
  obtain ⟨m,_,me,q,hq,sq⟩ := all p hp pt
  have nq : ¬ SameRow Q q o := by
    intro qo
    have mo := (am_zero w sq).mpr (.inr qo)
    exact hp.2.2.1 (am_rev ((rc_add_zero w mo).mp (an_swap w me)))
  have sp := pairing_below w me (divisor_within w hs (aq_live w sq ns nq) ⟨q,hq,sq⟩)
  have pr := (rad.2 r rad.1).mp (cd_self w rad.1) p hp.1 hp.2.1
    ((count_image_prime w hp.1 hp.2.1).mp hp) pt
  have nr := ((abc_radical_iff w ht nt).mp rad).2.1
  exact (abc_order w rad.1 hs).resolve_left fun rs =>
    read_no_back w sp (within_trans w (divisor_within w hp.1 nr pr) rs)

#print axioms abc_fresh_prime
#print axioms abc_fresh_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
