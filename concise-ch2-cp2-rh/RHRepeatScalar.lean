import RHRepeatForce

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


/-- Use the existing multiplication and adjoint graphs without assuming
    their field laws. The same paired motion supplies both graphs. -/
theorem repeat_scalar (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (run : Contact.Reproduce Q e) (ea : Contact.A Q e a) :
    ∃ u v, Contact.A Q e u ∧ am_star Q e o u v ∧ am_mul Q e o u u a := by
  rcases repeat_witness sym loop run a (frame_direction.mp ea) with z|⟨H,G,u,v,p,eu,ve,ua,_⟩
  · have ao : SameRow Q a o :=
      fun t => ⟨fun h => (z t h).elim,fun h => (zero t h).elim⟩
    exact ⟨a,o,ea,.inl ⟨ao,am_refl⟩,.inl ⟨ao,ao⟩⟩
  exact ⟨u,v,frame_direction.mpr ((p.1.2.2 eu e).mp am_unit),
    .inr ⟨H,G,pmv_of p,eu,ve⟩,.inr ⟨H,G,pmv_of p,eu,ua⟩⟩

/-- When the axis has literal names, this also discharges the older
    single-axis premise, including its positive contact witness. -/
theorem repeat_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (pin : DistinctAxis Q e) (run : Contact.Reproduce Q e) :
    sgl_axis Q e o := by
  intro a ra
  rcases repeat_roots sym loop run a (rw_align ra) with z|⟨H,G,u,p,eu,ua⟩
  · exact .inl (pin (.inr (fun ⟨t,_,ot⟩ => zero t ot))
      (fun t => ⟨fun h => (z t h).elim,fun h => (zero t h).elim⟩))
  obtain ⟨x,ex⟩ := p.2.1.1 e
  have ux := (p.2.2 eu ex).mp loop
  obtain ⟨y,xy,only⟩ := wa_positive pin ra (pmv_of p) eu ua ux
  exact .inr ⟨H,G,x,y,pmv_of p,⟨u,eu,ux⟩,xy,only⟩

#print axioms repeat_scalar
#print axioms repeat_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
