import BGClosed

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i j n p q c : X}
variable {K L : X → X → X → Prop}

/-- The tangent at the reference point gives a distinct rational
    intersection. Reading their chord returns the reference abscissa. -/
theorem bg_reference (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j)
    (npt : BJPoint Q e o c n j) (bad : ¬ BPFromContact Q e o c n) :
    ∃ z Z, BJPoint Q e o c z Z ∧ BPFromContact Q e o c z ∧ BJThird Q e o n n j z Z n := by
  have live := aq_live w nn (ri_two_live w two) (ri_two_live w two)
  obtain ⟨m,d,z,_,_,rz,first,hit,third,_⟩ :=
    (bp_double w kc lc hi hp pn two en curve npt.1 npt.2.1 npt.2.2).2.mpr live
  have from' := bp_from npt.1 npt.2.1 npt.2.2 hit third
  have ne := fun eq => bad (bs_move_contact w from' (am_rev eq))
  obtain ⟨Z,rZ,last,onZ⟩ := third.2.2.1
  obtain ⟨l,u,add,lz,mm⟩ := third.1
  obtain ⟨b,nz⟩ := (an_group w).reversible.toProbeSum.total n z
  exact ⟨z,Z,⟨rz,rZ,onZ⟩,from',m,b,u,nz,bp_swap w add lz nz,mm,.inl ⟨ne,d,first,last⟩⟩

#print axioms bg_reference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
