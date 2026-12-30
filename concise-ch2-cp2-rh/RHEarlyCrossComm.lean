import RHEarlyCross
import RHEarlyAddComm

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

/-- Pulling two slides back through the perpendicular symmetry
    transfers commutativity to the other direction. -/
theorem early_other_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (m : Slide Q e M) (n : Slide Q e N) (xy : M x y) (yz : N y z)
    (xu : N x u) (uv : M u v) : SameRow Q z v := by
  obtain ⟨a,ax⟩ := rot.1.right x
  obtain ⟨b,by'⟩ := rot.1.right y
  obtain ⟨c,cz⟩ := rot.1.right z
  obtain ⟨d,du⟩ := rot.1.right u
  obtain ⟨i,iv⟩ := rot.1.right v
  apply (ir_push_row rot.1 cz iv).mp
  exact axis_slide_comm sym loop zero rot fe run cover both slide oe
    (early_push rot.1.flip fe m) (early_push rot.1.flip fe n)
    ⟨x,y,ax,xy,by'⟩ ⟨y,z,by',yz,cz⟩ ⟨x,u,ax,xu,du⟩ ⟨u,v,du,uv,iv⟩

/-- Test the two compositions at the first direction. The two
    second-coordinate slides drop out of this comparison. -/
theorem early_cross_first (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (a : Slide Q f A) (b : Slide Q e B) (m : Slide Q f M) (n : Slide Q e N)
    (xy : Chain A B x y) (yz : Chain M N y z) (xu : Chain M N x u) (uv : Chain A B u v) :
    Same Q e z v := by
  obtain ⟨i,xi,iy⟩ := xy
  obtain ⟨j,yj,jz⟩ := yz
  obtain ⟨p,xp,pu⟩ := xu
  obtain ⟨q,uq,qv⟩ := uv
  obtain ⟨r,ir⟩ := m.toParallel.total i
  obtain ⟨s,ps⟩ := a.toParallel.total p
  have rs := axis_slide_comm sym loop zero rot fe run cover both slide oe a m xi ir xp ps
  have ne : ¬ Origin Q e := fun h => h e loop
  have rj := (m.toParallel.compare ne ir yj).mp (b.along iy)
  have sq := (a.toParallel.compare ne ps uq).mp (n.along pu)
  exact fun t et =>
    ((rj t et).trans (n.along jz t et)).symm.trans
      ((rs t).trans ((sq t et).trans (b.along qv t et)))

/-- The transverse test sees just the other two slides.
    Together the readings prove the equality of rows. -/
theorem early_cross_comm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (a : Slide Q f A) (b : Slide Q e B) (m : Slide Q f M) (n : Slide Q e N)
    (xy : Chain A B x y) (yz : Chain M N y z) (xu : Chain M N x u) (uv : Chain A B u v) :
    SameRow Q z v := by
  have first := early_cross_first sym loop zero rot fe run cover both slide oe a b m n xy yz xu uv
  refine both z v ((frame_directional sym).mpr first) ((frame_directional sym).mpr ?_)
  obtain ⟨i,xi,iy⟩ := xy
  obtain ⟨j,yj,jz⟩ := yz
  obtain ⟨p,xp,pu⟩ := xu
  obtain ⟨q,uq,qv⟩ := uv
  obtain ⟨r,xr⟩ := b.toParallel.total x
  obtain ⟨s,xs⟩ := n.toParallel.total x
  obtain ⟨c,rc⟩ := n.toParallel.total r
  obtain ⟨d,sd⟩ := b.toParallel.total s
  have cd := early_other_comm sym loop zero rot fe run cover both slide oe b n xr rc xs sd
  have nf : ¬ Origin Q f := fun h => (rot.1.origin fe).mp h e loop
  have ry := (b.toParallel.compare nf xr iy).mp (a.along xi)
  have su := (n.toParallel.compare nf xs pu).mp (m.along xp)
  have cz := (n.toParallel.compare nf rc jz).mp
    (fun t ft => (ry t ft).trans (m.along yj t ft))
  have dv := (b.toParallel.compare nf sd qv).mp
    (fun t ft => (su t ft).trans (a.along uq t ft))
  exact fun t ft => (cz t ft).symm.trans ((cd t).trans (dv t ft))

#print axioms early_other_comm
#print axioms early_cross_first
#print axioms early_cross_comm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
