import RHEarlyProbe
import RHEarlyAddChart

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

/-- The first-coordinate test of every compatible operation is
    forced by the axial slides. -/
theorem early_probe_coordinate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    {W Z : X → X → X → Prop} (p : ProbeSum Q W) (q : ProbeSum Q Z)
    (xy : W x y u) (xy' : Z x y v) : Same Q e u v := by
  obtain ⟨A,a,m,oa,xa⟩ := early_coordinate sym loop zero rot fe run cover slide oe x
  have ea := axis_sum_axis zero cover (show AxisSum Q f o a o a from ⟨A,m,oa,oa⟩)
  obtain ⟨i,ai⟩ := p.total a y
  obtain ⟨j,aj⟩ := q.total a y
  have ij := axis_sum_single sym loop zero rot fe run cover both
    (axis_sum_probe sym loop zero rot fe run cover both p ai ea)
    (axis_sum_probe sym loop zero rot fe run cover both q aj ea)
  have ne : ¬ Origin Q e := fun z => z e loop
  have ui := p.compatible ne xa (fun _ _ => Iff.rfl) xy ai
  have vj := q.compatible ne xa (fun _ _ => Iff.rfl) xy' aj
  exact fun t et => (ui t et).trans ((ij t).trans (vj t et).symm)

/-- Rotating both candidate operations tests the second coordinate
    by the same argument. No placement of arbitrary inputs is used. -/
theorem early_probe_agree (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    {W Z : X → X → X → Prop} (p : ProbeSum Q W) (q : ProbeSum Q Z)
    (xy : W x y u) (xy' : Z x y v) : SameRow Q u v := by
  obtain ⟨a,xa⟩ := rot.1.left x
  obtain ⟨b,yb⟩ := rot.1.left y
  obtain ⟨i,ui⟩ := rot.1.left u
  obtain ⟨j,vj⟩ := rot.1.left v
  have ij := early_probe_coordinate sym loop zero rot fe run cover both slide oe
    (push_probe rot.1 p) (push_probe rot.1 q)
    ⟨x,y,u,xa,yb,ui,xy⟩ ⟨x,y,v,xa,yb,vj,xy'⟩
  exact both u v
    ((frame_directional sym).mpr (early_probe_coordinate sym loop zero rot fe run cover both slide oe p q xy xy'))
    ((frame_directional sym).mpr (hs_turn_same rot.1.flip fe ui vj ij))

/-- The two slides compute precisely the intrinsic point sum.
    Saturation recovers each possible name for an output row. -/
theorem early_intrinsic (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) (x y z : X) :
    IntrinsicSum Q x y z ↔ CrossSum Q e f o x y z := by
  have p := early_probe sym loop zero rot fe run cover both slide oe
  refine ⟨?_,fun h => ⟨_,p,h⟩⟩
  rintro ⟨_,q,h⟩
  obtain ⟨w,xy⟩ := p.total x y
  have wz := early_probe_agree sym loop zero rot fe run cover both slide oe p q xy h
  obtain ⟨A,B,a,b,⟨i,oi,ix⟩,j,yj,jw⟩ := xy
  exact ⟨A,_,a,axis_slide_sat b,⟨i,oi,x,ix,am_refl⟩,j,yj,w,jw,wz⟩

#print axioms early_probe_coordinate
#print axioms early_probe_agree
#print axioms early_intrinsic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
