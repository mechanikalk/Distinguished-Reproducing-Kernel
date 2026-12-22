import AbcWindowLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d k L : X}

/-- Choose a prime above both d and the Lth power of the base d^k.
    Its leading digit locates a consecutive pair of powers. Reading
    each endpoint with the exponents exchanged gives the same rows. -/
theorem abc_band_range (w : rw_marked Q e o f M D P)
    (hd : CountPrime Q e o d) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hL : rc_count Q e o L) :
    ∃ p i j x y, CountPrime Q e o p ∧ Smaller Q e o d p ∧
      rc_count Q e o i ∧ IntrinsicSum Q i e j ∧ Smaller Q e o L j ∧
      rpow_at Q e o d i x ∧ rpow_at Q e o d j y ∧
      ∃ u v, rpow_at Q e o x k u ∧ rpow_at Q e o y k v ∧
        Within Q e o u p ∧ Smaller Q e o p v := by
  obtain ⟨B,dk,hB,nB,_⟩ := abc_power w hd.1 hd.2.1 hk
  obtain ⟨r,hr,rk⟩ := (rc_cases hk).resolve_left nk
  have eB := abc_smooth_above w (count_one w) hB ⟨r,hr,an_swap w rk⟩
    (abc_occurrence_growth w hd dk)
  obtain ⟨A,BL,hA,_⟩ := abc_power w hB nB hL
  obtain ⟨s,ds⟩ := (an_group w).reversible.toProbeSum.total d A
  obtain ⟨p,hp,sp⟩ := count_primes_unbounded w (count_add w hd.1 hA ds)
  have dp := abc_smooth_above w hd.1 hp.1 ⟨A,hA,ds⟩ sp
  have Ap := abc_smooth_above w hA hp.1 ⟨d,hd.1,an_swap w ds⟩ sp
  obtain ⟨i,digits⟩ := abc_digits_exists w hB eB hp.1 hp.2.1
  obtain ⟨hi,u,v,Bi,Bu,up,pv⟩ := abc_digits_range w hB eB digits
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  have hj := rc_succ hi ij
  have Bj := rpow_succ Bi ij Bu
  obtain ⟨g,hg,_,Ag⟩ := Ap
  have Av := abc_smooth_above w hA (abc_power_count w hB Bj) ⟨g,hg,Ag⟩ pv
  have Lj := (abc_index_strict w hB eB BL Bj).mpr Av
  obtain ⟨x,di,_⟩ := abc_power w hd.1 hd.2.1 hi
  obtain ⟨y,dj,_⟩ := abc_power w hd.1 hd.2.1 hj
  obtain ⟨I,_,ik⟩ := cd_mul w hi hk
  obtain ⟨J,_,jk⟩ := cd_mul w hj hk
  have du := abc_power_iterate w dk Bi (aq_comm w ik (cd_axis w hk))
  have dv := abc_power_iterate w dk Bj (aq_comm w jk (cd_axis w hk))
  exact ⟨p,i,j,x,y,hp,dp,hi,ij,Lj,di,dj,u,v,abc_lift_factor_power w hk ik di du,
    abc_lift_factor_power w hk jk dj dv,up,pv⟩

#print axioms abc_band_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
