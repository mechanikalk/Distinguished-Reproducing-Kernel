import AbcOccurrenceReduce
import AbcOccurrenceData
import AbcOccurrenceFourth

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

/-- Singleton primes add no cost. Apply the simultaneous bound at
    2k to u rad(u), whose positive multiplicities greater than one
    agree with those of n and whose size is at most u^2. -/
theorem abc_occurrence_sharp (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧
      ∀ n r u, rc_count Q e o n → (¬ SameRow Q n o) → AbcRadical Q e o n r →
        rc_count Q e o u → (¬ SameRow Q u o) → am_mul Q e o r u n →
        ∃ t x y, rc_count Q e o t ∧ (¬ SameRow Q t o) ∧ AbcOccurrenceCover Q e o n t ∧
          rpow_at Q e o t k x ∧ am_mul Q e o H u y ∧ Within Q e o x y ∧
          ∀ g h, AbcOccurrenceData Q e o n r u g h → CountDvd Q e o h t ∧
            ∀ z, rpow_at Q e o h k z → Within Q e o z y := by
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have prime := abc_leg_two_prime w two
  obtain ⟨l,hl,kd⟩ := cd_mul w hk prime.1
  obtain ⟨H,hH,nH,all⟩ := abc_occurrence_uniform w hl (aq_live w kd nk prime.2.1)
  refine ⟨H,hH,nH,?_⟩
  intro n r u hn nn rad hu nu ru
  obtain ⟨s,support⟩ := abc_radical_exists w hu nu
  have ns := ((abc_radical_iff w hu nu).mp support).2.1
  obtain ⟨v,hv,su⟩ := cd_mul w support.1 hu
  obtain ⟨t,A,B,ht,nt,cover,tl,Hv,AB⟩ := all v hv (aq_live w su ns nu)
  have full := abc_occurrence_reduce w hn nn rad hu nu ru support su ht cover
  obtain ⟨x,tk,hx,nx,_⟩ := abc_power w ht nt hk
  obtain ⟨X',xd,_⟩ := abc_power w hx nx prime.1
  have xd' := rpow_move w xd am_refl am_refl (rpow_unique w (abc_power_iterate w tk xd kd) tl)
  obtain ⟨U,hU,uu⟩ := cd_mul w hu hu
  obtain ⟨V,_,HU⟩ := cd_mul w hH hU
  obtain ⟨y,_,Hy⟩ := cd_mul w hH hu
  have le := divisor_within w support.1 nu ((support.2 u hu).mpr (fun _ _ _ _ div => div))
  have vU := abc_mul_mono w support.1 hu le (abc_within_self w u) su uu
  have BV := abc_mul_mono w hH hU (abc_within_self w H) vU Hv HU
  have xy := abc_occurrence_fourth w hx nx hu nu hH nH prime.1 prime.2.1 xd'
    (rpow_succ (rpow_one w (cd_axis w hu)) two uu) HU Hy (within_trans w AB BV)
  refine ⟨t,x,y,ht,nt,full,tk,Hy,xy,?_⟩
  rintro g h ⟨_,_,_,_,_,_,_,factor,_,_,test⟩
  have div := test t ht full
  exact ⟨div,fun _ z => within_trans w
    (abc_power_mono w factor.1 ht (divisor_within w factor.1 nt div) z tk) xy⟩

#print axioms abc_occurrence_sharp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
