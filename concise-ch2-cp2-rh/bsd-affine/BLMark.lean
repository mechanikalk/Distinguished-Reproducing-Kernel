import BLPrime

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B : X} {C F G : X → X → Prop}

/-- Count the affine cells left after removing the same rational
    marks at every prime outside one exception count. -/
def BLAffine (Q : X → X → Prop) (e o A B : X) (C G : X → X → Prop) : Prop :=
  BVOutside Q e o (fun p => ∃ m a s, am_mul Q e o p p m ∧
    CountRead Q e o (BVLeft Q e o A B p C) m a s ∧ ∀ v, G p v → SameRow Q v a)

/-- Removing the unit for infinity from the fitting equation leaves
    exactly the weight in the prime return. -/
theorem bl_affine (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) (coeff : BOData Q e o G) (ret : BLReturn Q e o F G) :
    BVFit Q e o A B C F ↔ BLAffine Q e o A B C G := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  constructor
  · intro fit
    refine bv_map fit ?_
    rintro p hp ⟨R,⟨m,a,s,pp,read,ae⟩,rule⟩
    refine ⟨m,a,s,pp,read,?_⟩
    intro v gp
    obtain ⟨u,fp⟩ := data.1 p hp.1 hp.2.1
    obtain ⟨T,ep⟩ := plus e p
    have ua := az_difference w (rule u T fp ep) ep (an_swap w ae)
    exact grp.cancel (bl_prime w data unit coeff ret hp fp gp) ua am_refl
  intro affine
  refine bv_map affine ?_
  rintro p hp ⟨m,a,s,pp,read,rule⟩
  obtain ⟨R,ae⟩ := plus a e
  refine ⟨R,⟨m,a,s,pp,read,ae⟩,?_⟩
  intro u T fp ep
  obtain ⟨v,gp⟩ := coeff.1 p hp.1 hp.2.1
  have ua := (ag_rows w am_refl (rule v gp) am_refl).mp (bl_prime w data unit coeff ret hp fp gp)
  exact defect_assoc w (an_swap w ae) (an_swap w ua) ep

/-- The marks can be chosen along one independent chain. -/
def BLRealize (Q : X → X → Prop) (e o A B : X) (G : X → X → Prop) : Prop :=
  ∃ s H C, BVPick Q e o A B s H C ∧ BLAffine Q e o A B C G

theorem bl_realize (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) (coeff : BOData Q e o G) (ret : BLReturn Q e o F G) :
    BVRealize Q e o A B F ↔ BLRealize Q e o A B G := by
  constructor
  · rintro ⟨s,H,marks,pick,fit⟩
    exact ⟨s,H,marks,pick,(bl_affine w data unit coeff ret).mp fit⟩
  rintro ⟨s,H,marks,pick,affine⟩
  exact ⟨s,H,marks,pick,(bl_affine w data unit coeff ret).mpr affine⟩

#print axioms BLAffine
#print axioms bl_affine
#print axioms BLRealize
#print axioms bl_realize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
