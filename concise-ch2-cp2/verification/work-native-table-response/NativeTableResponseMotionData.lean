import NativeTableResponseFixed

/-! A single law covers every pair of entries with identical dilation probes. Only one occupied cell anywhere in the table is required. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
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

def MotionData (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  LocalSpine Q e f o ∧ (∃ x y z, K x y z) ∧
    ∀ U V x y k, Dilation Q U → Dilation Q V → U e x → V e k →
      Radial Q e y → SameProbes Q e y k e →
      ∀ a b, SameProbes Q a b x y → ∀ z, K a b z ↔ ∃ t, K e e t ∧ Path Q e U V z t

theorem MotionData.spine (d : MotionData K e f o) : Spine (KernelEdges K) e f o := d.1.spine

theorem MotionData.column (d : MotionData K e f o)
    (g : Projective.pairing (KernelEdges K) e x y a)
    (u : Dilation (KernelEdges K) U) (ua : U e a) (z : X) :
    K x y z ↔ ∃ t, K e e t ∧ Path (KernelEdges K) e U Eq z t :=
  d.2.2 U Eq a e e u (identity_dilation _) ua rfl (.inl rfl) (fun _ _ => Iff.rfl)
    x y ((probe_equal d.spine g (probe_unit d.spine g.1)).mpr rfl) z

theorem motion_iff : MotionData K e f o ↔ Uncalibrated K e f o := by
  constructor
  · intro d
    have p := d.spine
    refine ⟨d.1,?_,fun U V x y k u v ux vk ry s =>
      d.2.2 U V x y k u v ux vk ry s x y (fun _ _ => Iff.rfl),?_⟩
    · intro x y a b t z
      obtain ⟨_,r,g,_⟩ := pair_value p x y
      obtain ⟨_,u,ua⟩ := p.moves.dilations _ r
      exact (d.column g u ua z).trans (d.column ((probe_pair p t _).mp g) u ua z).symm
    · obtain ⟨x,y,z,t⟩ := d.2.1
      obtain ⟨_,r,g,_⟩ := pair_value p x y
      obtain ⟨_,u,ua⟩ := p.moves.dilations _ r
      obtain ⟨_,k,_⟩ := (d.column g u ua z).mp t
      exact ⟨_,k⟩
  · rintro ⟨l,b,s,_,k⟩
    exact ⟨l,⟨_,_,_,k⟩,fun U V x y a u v ux va ry t i j g z =>
      (b i j x y g z).trans (s U V x y a u v ux va ry t z)⟩

#print axioms MotionData
#print axioms MotionData.spine
#print axioms MotionData.column
#print axioms motion_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
