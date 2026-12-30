import RHCoreReading

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i x u : X} {A : (X × X) × X × X}

/-- At zero shift every stored power is the unit. On a nonempty path
    the symmetric core therefore reads the endpoint norm plus one. -/
theorem core_zero (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (path : CorePath Q e o i e x A) (value : CoreValue Q A u)
    (non : ¬ LatticeUnit Q e o i x) :
    ∃ m, NormAt Q e o x m ∧ IntrinsicSum Q m e u := by
  have power : SameRow Q A.2.2 e :=
    path (fun _ B => SameRow Q B.2.2 e) (fun _ _ => am_refl)
      (fun _ _ _ _ _ _ _ ih _ _ step => am_congr w step.2.2 am_one_left am_refl ih)
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨m,_,_,xm,eu,zp,a,sw,am⟩ := core_channels w hi am_unit (zero e).1 path value non
  have so := (am_zero w zp).mpr (.inl am_refl)
  have ae : a = e := pin (.inl rfl) (group.single ((ag_rows w so power am_refl).mp sw) (zero e).1)
  subst a
  exact ⟨m,xm,(ag_rows w am_refl am_refl (am_congr w eu am_one_left am_refl am_refl)).mp
    (an_swap w am)⟩

#print axioms core_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
