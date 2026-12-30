import RHEarlyAcross
import RHEarlyLaws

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

/-- The existing group package includes a separate four-direction
    requirement. A single live diagonal supplies this last part. -/
theorem early_group (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (corner : T f c) (live : ¬ RawRead Q e c c o) : ag_laws Q o := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨rev,single,assoc,comm,cancel,inv⟩ := early_abelian sym loop zero rot fe run cover both slide oe
  have slides := Generation.slides_of_reversible ⟨o,zero⟩ rev
  have ff := early_four sym loop zero rot fe whole cover both slide oe corner live
  have read {W : X → X → X → Prop} {x y : X} (p : ProbeSum Q W)
      (v : IntrinsicSum Q x y o) : ∃ z, W x y z ∧ SameRow Q z o := by
    obtain ⟨z,g⟩ := p.total x y
    exact ⟨z,g,single ⟨_,p,g⟩ v⟩
  refine ⟨zero,slides,ff,rev,single,assoc,comm,cancel,inv,?_,
    fun h g s t => early_probe_agree sym loop zero rot fe run cover both slide oe h g s t,?_⟩
  · exact fun nk ox => slides _ nk _ _ ox
  intro x
  obtain ⟨y,u,v⟩ := inv x
  exact ⟨y,fun p => ⟨read p u,read p v⟩⟩

#print axioms early_group
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
