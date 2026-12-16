import NativeStateSymmetryTransport
import NativeStateSymmetryAcross
import NativeStateSymmetryForm
import NativeStateSymmetryAxial

/-! The three tests for a presentation travel together through incidence correspondences. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem central_bridge (sp : Spine P g i j) (c : Polar.Central Q e o)
    (d : Bridge Q P D) (m : D e g) (dj : D o j) : Polar.Central P g j := by
  intro M N l n mo no a b u v ma nb mu nv
  obtain ⟨x,dx⟩ := d.right a
  obtain ⟨y,dy⟩ := d.right b
  obtain ⟨z,dz⟩ := d.right u
  obtain ⟨w,dw⟩ := d.right v
  have eq := c _ _ (transport_parallel d.flip l) (transport_parallel d.flip n)
    ⟨j,j,dj,mo,dj⟩ ⟨j,j,dj,no,dj⟩ x y z w
    ⟨g,a,m,ma,dx⟩ ⟨g,b,m,nb,dy⟩ ⟨b,u,dy,mu,dz⟩ ⟨a,v,dx,nv,dw⟩
  exact sp.axis (sp.parallel_axis n no (sp.parallel_axis l mo (.inl rfl) ma) nv)
    (d.same_row (x:=w) (eq ▸ dz) dw)

theorem carried_presentation (h : Presents Q e f o) (d : Bridge Q P D)
    (m : D e g) (dj : D o j) (sp : Spine P g i j) : Presents P g i j := by
  obtain ⟨_,a,c⟩ := presentation_iff.mp h
  exact presentation_iff.mpr ⟨sp,push_anchor d m a,central_bridge sp c d m dj⟩

theorem bijective_presentation (h : Presents Q e f o) (d : Bridge Q P D) (r : RigidMap D)
    (m : D e g) (n : D f i) (dj : D o j) : Presents P g i j := by
  obtain ⟨p,a,c⟩ := presentation_iff.mp h
  exact presentation_iff.mpr ⟨transport_spine p d r m n dj,push_anchor d m a,
    transport_central c d r m dj⟩

theorem move_iff (h : Presents Q e f o) (d : Bridge Q P D)
    (m : D e g) (n : D f i) (dj : D o j) :
    Presents P g i j ↔ DistinctAxis P g ∧ Thin P :=
  (Iff.intro (fun t : Presents P g i j => t.realizes.spine)
    (carried_presentation h d m dj)).trans (across_criterion h.realizes.spine d m n dj)

theorem movable_iff (h : Pointed Q e) (d : Bridge Q P D) (m : D e g) :
    Pointed P g ↔ DistinctAxis P g ∧ Thin P := by
  obtain ⟨f,o,t⟩ := h
  obtain ⟨i,n⟩ := d.left f
  obtain ⟨j,u⟩ := d.left o
  constructor
  · rintro ⟨_,_,k⟩
    exact ⟨fun r => k.realizes.spine.axis r,k.realizes.spine.thin⟩
  exact fun a => ⟨i,j,(move_iff t d m n u).mpr a⟩

#print axioms central_bridge
#print axioms carried_presentation
#print axioms bijective_presentation
#print axioms move_iff
#print axioms movable_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
