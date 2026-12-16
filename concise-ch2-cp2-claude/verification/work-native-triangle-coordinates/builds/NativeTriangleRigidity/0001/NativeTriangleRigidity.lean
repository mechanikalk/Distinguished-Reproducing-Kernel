import NativeTriangleMotion

/-! A unit scalar moves the ray by multiplication on either side. Agreement at the marked phase implies equality on the whole ray, first for that phase and then for every unit scalar. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


variable (h : FactorGeometry Q e f o)
include h

theorem rigid_rotation (rigid : RayRigidity Q e i) (ab : Adjoint Q e f a b)
    (unit : Times Q e f a b e) (matchAt : CommutesAt Q e f a i) : ScalarCentre Q e f a := by
  obtain ⟨D,d,r,action⟩ := left_bridge h ab unit
  have p := h.spine
  have m := (probe_symmetry_iff p).mpr (right_pairing p ab unit)
  obtain ⟨w,ai,ia⟩ := matchAt
  intro x y ax
  have rx := (product_axes ax).2
  obtain ⟨z,xa⟩ := p.product rx ab.radial
  have eq := rigid D _ d r m
    ⟨a,action (p.unit_right ab.radial),RightScale.axis p (p.unit_left ab.radial)⟩
    ⟨w,action ai,RightScale.axis p ia⟩ rx (action ax) (RightScale.axis p xa)
  exact eq.symm ▸ xa

theorem rigid_units (rigid : RayRigidity Q e i) (ai : Adjoint Q e f i j)
    (ij : Times Q e f i j e) (ab : Adjoint Q e f a b) (unit : Times Q e f a b e) :
    ScalarCentre Q e f a := by
  obtain ⟨_,ii⟩ := h.spine.product ai.radial ai.radial
  obtain ⟨_,ia⟩ := h.spine.product ai.radial ab.radial
  have k := rigid_rotation h rigid ai ij ⟨_,ii,ii⟩ ia
  exact fun {_ _} m => rigid_rotation h rigid ab unit ⟨_,k,ia⟩ m

theorem rigid_abelian (rigid : RayRigidity Q e i) (phase : AxialPhase Q e f o i) :
    Abelian Q e f := by
  have p := h.spine
  obtain ⟨_,ai,ij,z⟩ := phase
  intro t x u tx
  have rt := (product_axes tx).1
  have all {a b} (aa : Adjoint Q e f a b) (unit : Times Q e f a b e) :
      CommutesAt Q e f t a := by
    obtain ⟨_,at'⟩ := p.product aa.radial rt
    exact ⟨_,rigid_units h rigid ai ij aa unit at',at'⟩
  exact skew_total p rt (fun ax s => skew_commute p rt all ax s) ⟨_,ai,ij,z⟩
    (fun m => rigid_units h rigid ai ij ai ij m) tx

theorem rigid_frame (frame : RigidFrame Q e i) : Abelian Q e f ∧ AxialPhase Q e f o i := by
  have ph := (phase_image_iff h.spine h.anchor).mp frame.1
  exact ⟨fun t => rigid_abelian h frame.2 ph t,ph⟩

#print axioms rigid_rotation
#print axioms rigid_units
#print axioms rigid_abelian
#print axioms rigid_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
