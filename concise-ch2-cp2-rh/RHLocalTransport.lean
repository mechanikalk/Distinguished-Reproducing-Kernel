import RHEarlyPlacement
import RHReadingPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- The second motion carries the tests for the first. Row equality
    and the absence of a common contact pass in both directions. -/
theorem local_direction (tr : ContactTransport Q R S) (ka : R k a) (xb : R x b) :
    Contact.A Q k x ↔ Contact.A Q a b := by
  obtain ⟨_,_,left,right,edge,_⟩ := tr
  constructor
  · rintro (row|miss)
    · left
      intro u
      obtain ⟨t,tu⟩ := right u
      exact (edge xb tu).symm.trans ((row t).trans (edge ka tu))
    right
    rintro ⟨u,au,bu⟩
    obtain ⟨t,tu⟩ := right u
    exact miss ⟨t,(edge ka tu).mpr au,(edge xb tu).mpr bu⟩
  rintro (row|miss)
  · left
    intro t
    obtain ⟨u,tu⟩ := left t
    exact (edge xb tu).trans ((row u).trans (edge ka tu).symm)
  right
  rintro ⟨t,kt,xt⟩
  obtain ⟨u,tu⟩ := left t
  exact miss ⟨u,(edge ka tu).mp kt,(edge xb tu).mp xt⟩

/-- Agreement of the two inputs at a common output also controls
    both outputs at a common input. Thus the inverse pair qualifies. -/
theorem local_reverse_transport (tr : ContactTransport Q R S) :
    ContactTransport Q (fun a x => R x a) (fun b y => S y b) := by
  refine ⟨tr.2.1,tr.1,tr.2.2.2.1,tr.2.2.1,?_,?_⟩
  · intro a b x y xa yb
    exact (tr.2.2.2.2.1 xa yb).symm
  intro a b x xa xb k
  obtain ⟨s,sk⟩ := tr.2.1 k
  obtain ⟨y,yb⟩ := tr.2.1 b
  have dir := tr.2.2.2.2.2 yb xb s
  exact (local_direction tr sk xa).symm.trans (dir.symm.trans (local_direction tr sk yb))

/-- Calibration on the two marked directions suffices. Run the
    transport backwards from the reference to the transverse mark
    and recover the contact law for the same motion in both slots. -/
theorem local_transport (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (tr : ContactTransport Q R S)
    (fe : R f e) (ff : Q f f)
    (quiet : ∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) :
    hs_perp_motion Q R := by
  have off : ¬ ∀ t, Contact.A Q e t := fun all => quiet f e fe e (all f) loop
  have back := contact_bridge sym loop off run (local_reverse_transport tr) loop fe fe ff
  exact ⟨back.flip,fun x u xu y yx => quiet x u xu y (frame_direction.mpr yx)⟩

#print axioms local_direction
#print axioms local_reverse_transport
#print axioms local_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
