import NativePairedActionsBase

/-! The two widths of a projective chord determine a normalized area ratio. Both axes and outputs are points. All operations are comparisons of incidence, sums compatible with probes, and radial moves. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Join (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e x ∧ Radial Q e y ∧ Radial Q e z ∧ IntrinsicSum Q x y z

def Send (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e y ∧ ∃ D, Dilation Q D ∧ D e x ∧ D y z

def Width (Q : X → X → Prop) (e x w : X) :=
  ∃ a, Send Q e x w a ∧ Join Q e w a e

def Chord (Q : X → X → Prop) (e x w u v t d : X) :=
  Width Q e x w ∧ Width Q e u v ∧ Join Q e x t u ∧ ¬ Origin Q t ∧ Join Q e v d w

def Balance (Q : X → X → Prop) (e w v t d z : X) :=
  ∃ a b c, Send Q e d w a ∧ Send Q e a z b ∧ Send Q e b w c ∧ Send Q e v t c

def Density (Q : X → X → Prop) (e x z : X) :=
  (∃ w u v t d, Chord Q e x w u v t d ∧ Balance Q e w v t d z) ∨
  ((¬ ∃ w, Width Q e x w) ∧ Origin Q z)

theorem join_iff (p : Spine Q e f o) : Join Q e x y z ↔ Plus Q e f x y z :=
  p.incidence.projective_plus p.moves _ _ _

theorem send_iff (p : Spine Q e f o) : Send Q e x y z ↔ Times Q e f x y z := by
  constructor
  · rintro ⟨ry,_,d,dx,dy⟩
    exact p.incidence.product p.moves d dx ry dy
  · intro h
    obtain ⟨rx,ry⟩ := product_axes h
    obtain ⟨_,d,dx⟩ := p.moves.dilations x rx
    obtain ⟨_,dy⟩ := d.total y
    exact ⟨ry,_,d,dx,p.incidence.rays.single (p.incidence.product p.moves d dx ry dy) h ▸ dy⟩

#print axioms Join
#print axioms Send
#print axioms Width
#print axioms Chord
#print axioms Balance
#print axioms Density
#print axioms join_iff
#print axioms send_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
