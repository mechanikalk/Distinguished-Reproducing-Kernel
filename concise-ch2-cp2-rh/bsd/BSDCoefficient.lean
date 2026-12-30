import HVFound

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i p n q z c t : X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- At a prime endpoint every order admits the same trial. The prefix
    is a unit, and the last prime has the endpoint's norm by rows. -/
theorem bsd_prime_trial (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (en : IntrinsicSum Q e n q) (rz : Aligned Q e z) (qz : IntrinsicSum Q q z c)
    (seq : HVSequence Q e o i p C) : HVAt Q C z z c e := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨x,nz⟩ := (an_group w).reversible.toProbeSum.total n z
  suffices Gaussian Q e o i p ∧
      (LatticeUnit Q e o i p → C z z e o o e o o o o) ∧
      (PrimeEquation Q e o i p → NormAt Q e o p n → C z z x z e e e e o o)
    from ⟨x,z,e,e,e,e,o,o,this.2.2 hp pn,an_swap w (az_rotate w en nz qz),(zero e).2⟩
  refine seq (fun a T => Gaussian Q e o i a ∧
    (LatticeUnit Q e o i a → T z z e o o e o o o o) ∧
    (PrimeEquation Q e o i a → NormAt Q e o a n → T z z x z e e e e o o)) ?_ ?_
  · exact ⟨(unit_one w hi).1,fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      fun he => (he.2.2.1 (associate_self w hi e)).elim⟩
  rintro a T r b m ⟨ha,start,_⟩ hr ra rm
  refine ⟨gaussian_mul w hi hr.1 ha ra,?_,?_⟩
  · intro unit
    exact (hr.2.2.1 ((associate_unit w).mpr (product_unit w hi hr.1 ha ra unit).1)).elim
  intro hb bn
  have factor := (hb.2.2.2 r a b hr.1 ha ra (associate_self w hi b)).resolve_left
    (fun h => hr.2.2.1 h.1)
  have old := start ((associate_unit w).mp factor.2)
  have nm := norm_unique w (hj_same_norm w hi bn hr.1 factor.1) rm
  have mz := (ag_rows w nm am_refl am_refl).mp nz
  have axis := (norm_pair_axis w rm).1
  have left : HVDelta Q e o z z m e o o o x z e e :=
    ⟨⟨z,m,am_one_right w rz,(zero z).1,am_one_right w axis,mz⟩,
      e,(zero e).1,second_start w rz axis⟩
  have right : HVDelta Q e o z z m o e o o e e o o :=
    ⟨second_start w rz axis,o,(zero o).1,
      o,o,am_zero_right w rz,(zero o).1,am_zero_right w axis,(zero o).1⟩
  exact ⟨e,o,o,e,o,o,o,o,old,left,right⟩

/-- The full one-prime trace is 1 + n + z. The coefficient is the
    recovered unit for every shift, including the vanishing one. -/
theorem bsd_coefficient (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (en : IntrinsicSum Q e n q) (rz : Aligned Q e z) :
    HVCoefficient Q e o i z p c t ↔ IntrinsicSum Q q z c ∧ SameRow Q t e := by
  constructor
  · intro coeff
    obtain ⟨T,seq,val⟩ := hv_order coeff
    obtain ⟨a,qz⟩ := (an_group w).reversible.toProbeSum.total q z
    have trial := bsd_prime_trial w hi hp pn en rz qz seq
    obtain ⟨ca,te⟩ := (hv_unique w seq trial).mp val
    exact ⟨(ag_rows w am_refl am_refl ca).mpr qz,te⟩
  rintro ⟨qz,te⟩
  have seq : HVSequence Q e o i p (HVNext Q e o (HVId e o) n) :=
    fun _ start step => step e (HVId e o) p p n start hp
      (am_one_right w (gaussian_axis w hp.1)) pn
  have trial := bsd_prime_trial w hi hp pn en rz qz seq
  exact hv_at seq ((hv_unique w seq trial).mpr ⟨am_refl,te⟩)

#print axioms bsd_prime_trial
#print axioms bsd_coefficient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
