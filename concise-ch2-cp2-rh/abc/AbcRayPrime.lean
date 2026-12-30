import AbcMirrorLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d p s t u v x y : X}

/-- Multiply the sum by y^(p−2). The second term returns to the unit,
    while the first equals (a · b^(p−2))^u. Its negative unit remainder
    forces 2u to divide the return exponent p−1. -/
theorem abc_ray_prime (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dt : rpow_at Q e o d t u) (du : am_mul Q e o d u v)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ax : rpow_at Q e o a u x)
    (by' : rpow_at Q e o b u y) (xy : IntrinsicSum Q x y s)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o p d)
    (ps : CountDvd Q e o p s) (np : ¬ CountDvd Q e o p y) :
    ∃ m, rc_count Q e o m ∧ IntrinsicSum Q m e p ∧ CountDvd Q e o v m := by
  obtain ⟨m,hm,me⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nm : ¬ SameRow Q m o :=
    fun mo => hp.2.2.1 (am_rev ((rc_add_zero w mo).mp (an_swap w me)))
  obtain ⟨h,hh,he⟩ := (rc_cases hm).resolve_left nm
  have hu := rpow_count ax
  have hx := abc_power_count w ha ax
  have hy := abc_power_count w hb by'
  obtain ⟨g,_,bg,_⟩ := rpow_total w (cd_axis w hb) hh
  have hg := abc_power_count w hb bg
  obtain ⟨l,_,gl,_⟩ := rpow_total w (cd_axis w hg) hu
  obtain ⟨r,_,yr,_⟩ := rpow_total w (cd_axis w hy) hh
  have yl := rpow_move w yr am_refl am_refl (abc_swap_indices w hu hh by' bg yr gl)
  have hl := abc_power_count w hg gl
  obtain ⟨c,hc,ag⟩ := cd_mul w ha hg
  obtain ⟨A,hA,xl⟩ := cd_mul w hx hl
  obtain ⟨B,_,yB⟩ := cd_mul w hy hl
  obtain ⟨S,_,sl⟩ := cd_mul w (count_add w hx hy xy) hl
  have cA := (rpow_product w ag ax gl).mpr xl
  have Be := abc_prime_return w hp me hy np (rpow_succ yl he yB)
  have AB := ad_right w (an_group w) xy xl yB sl
  obtain ⟨L,Ae⟩ := (an_group w).reversible.toProbeSum.total A e
  have SL := residue_add_right w hp.1 hp.2.1 Be hA (an_swap w AB) (an_swap w Ae)
  have pL := residue_dvd_transport w hp.1 SL (cd_trans w ps ⟨l,hl,sl⟩)
  have pc : ¬ CountDvd Q e o p c := by
    intro div
    have pd := abc_leg_two_prime w two
    obtain ⟨k,hk,ke⟩ := (rc_cases hu).resolve_left (abc_power_live w pd.1 pd.2.1 dt)
    obtain ⟨q,_,cq,_⟩ := rpow_total w (cd_axis w hc) hk
    have pA := cd_trans w div ⟨q,abc_power_count w hc cq,(rpow_step w cq ke).mp cA⟩
    obtain ⟨i,hi,pi⟩ := cd_diff w hp.1 (count_one w) pA pL Ae
    exact hp.2.2.1 (factor_one w hp.1 hi pi).1
  obtain ⟨z,_,cz,_⟩ := rpow_total w (cd_axis w hc) hm
  exact ⟨m,hm,me,abc_negative_order w two hp odd hc dt cA Ae pL cz
    (abc_prime_return w hp me hc pc cz) du⟩

#print axioms abc_ray_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
