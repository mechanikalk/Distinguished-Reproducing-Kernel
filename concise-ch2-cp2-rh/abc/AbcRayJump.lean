import AbcMirrorLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b j x y V H Y : X}

/-- From H onward, no quotient of consecutive least inputs contains
    a prime congruent to the unit modulo V. -/
def AbcRayStill (Q : X → X → Prop) (e o j V H : X) : Prop :=
  ∀ h c x y q p, rc_count Q e o h → Within Q e o H h → IntrinsicSum Q h e c →
    AbcFirstInput Q e o j h x → AbcFirstInput Q e o j c y → rc_count Q e o q →
    am_mul Q e o x q y → CountPrime Q e o p → CountDvd Q e o p q →
    ¬ CongruentCount Q e o V p e

/-- A divisor supported on these primes already divides the least input
    at H. Cancellation removes each later quotient in full. -/
theorem abc_ray_still_bound (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hH : rc_count Q e o H)
    (first : AbcFirstInput Q e o j H x) (still : AbcRayStill Q e o j V H)
    (hY : rc_count Q e o Y) (next : AbcFirstInput Q e o j Y y)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (good : ∀ p, CountPrime Q e o p → CountDvd Q e o p b → CongruentCount Q e o V p e)
    (by' : CountDvd Q e o b y) : CountDvd Q e o b x := by
  refine rc_induct hY (fun c => ∀ z, AbcFirstInput Q e o j c z →
    CountDvd Q e o b z → CountDvd Q e o b x) ?_ ?_ y next by'
  · intro c co z endpt bz
    have cH : Within Q e o c H := ⟨H,hH,an_swap w ((rc_add_zero w co).mpr am_refl)⟩
    exact cd_trans w bz (abc_first_mono w endpt first cH)
  intro h c hh prev hc z endpt bz
  rcases abc_order w hH hh with Hh|low
  · obtain ⟨a,start⟩ := abc_first_exists w hj hh
    obtain ⟨q,hq,aq⟩ := abc_first_mono w start endpt ⟨e,count_one w,hc⟩
    have nq : ¬ SameRow Q q o := fun qo => endpt.2.1 ((am_zero w aq).mpr (.inr qo))
    have cop : CountCoprime Q e o b q :=
      abc_direct_coprime w nb (fun p hp pb pq =>
        still h c a z q p hh Hh hc start endpt hq aq hp pq (good p hp pb))
    obtain ⟨t,_,bq⟩ := cd_mul w hb hq
    have qa := aq_comm w aq (cd_axis w hq)
    have tz := crt_product_dvd w hb hq bq cop bz ⟨a,start.1,qa⟩
    exact prev a start (abc_dvd_cancel w nq (aq_comm w bq (cd_axis w hq)) qa tz hb)
  exact cd_trans w bz (abc_first_mono w endpt first (abc_occurrence_succ w low hc))

/-- Once the least input is fixed, every consecutive quotient is the
    unit. The same cutoff therefore excludes prime factors for every V. -/
theorem abc_ray_still_of_uniform (w : rw_marked Q e o f M D P)
    (all : AbcUniform Q e o) (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o) (V : X) :
    ∃ H, rc_count Q e o H ∧ AbcRayStill Q e o j V H := by
  obtain ⟨r,H,hr,rr,fixed⟩ := (abc_first_fixed w hj).mp ((abc_column_identify w).mp all j hj nj)
  refine ⟨H,count_mul w hr hr rr,?_⟩
  rintro h c a z q p hh Hh hc start endpt _ aq hp ⟨t,ht,pt⟩ _
  have Hc := within_trans w Hh (show Within Q e o h c from ⟨e,count_one w,hc⟩)
  have zr := abc_first_unique w endpt (fixed c (rc_succ hh hc) Hc)
  have ra := abc_first_unique w (fixed h hh Hh) start
  have qe := (am_cancel w start.2.1 aq (am_one_right w (cd_axis w start.1))).mpr (am_trans zr ra)
  exact hp.2.2.1 (factor_one w hp.1 ht (am_move w pt am_refl am_refl qe)).1

#print axioms AbcRayStill
#print axioms abc_ray_still_bound
#print axioms abc_ray_still_of_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
