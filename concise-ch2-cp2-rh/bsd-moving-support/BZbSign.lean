import BZbBand

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f m n x : X}

/-- A failure fixes the sign before any smaller support is considered.
    Every deletion that leaves a bounded reading has positive loss
    in this one orientation at the same endpoint. -/
theorem bzb_sign (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n)
    (hx : Whole Q e o x) (miss : ¬ BEBox Q e o m e n x) :
    ∃ k u v, (SameRow Q k m ∨ IntrinsicSum Q m k o) ∧
      am_mul Q e o k x u ∧ am_mul Q e o n n v ∧ Smaller Q e o v u ∧
      ∀ y z, Whole Q e o y → BEBox Q e o m e n y → IntrinsicSum Q y z x →
        ∃ a, am_mul Q e o k z a ∧ Smaller Q e o o a := by
  obtain ⟨v,_,sq⟩ := cd_mul w hn hn
  obtain ⟨k,u,sign,kx,high⟩ := (byn_orient w (count_one w) (am_one_live w)
    hm (count_one w) am_one_left am_one_left hn hx sq am_one_left).resolve_left miss
  have km : SameRow Q k m ∨ IntrinsicSum Q m k o := by
    rcases sign with eq|neg
    · exact .inl eq
    exact .inr (an_swap w neg)
  refine ⟨k,u,v,km,kx,sq,high,?_⟩
  intro y z _ bound sum
  obtain ⟨b,ky,_⟩ := am_total w (ad_axis w kx) y
  obtain ⟨a,kz,_⟩ := am_total w (ad_axis w kx) z
  have low := byn_bound w sign bound ky sq am_one_left
  have vo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) v).2
  exact ⟨a,kz,byn_sub w vo (ag_distrib w sum ky kz kx) low high⟩

#print axioms bzb_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
