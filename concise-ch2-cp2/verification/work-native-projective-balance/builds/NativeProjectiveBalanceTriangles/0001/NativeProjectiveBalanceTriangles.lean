import NativeProjectiveBalanceAnchor
import NativeProjectiveBalanceWeight
import NativeProjectiveBalanceEqual

/-! The common output at all equal right pairs is pinned by the constant row. At the two axes it determines every stopping label. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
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

theorem self_transfer (d : Frame K e f o) :
    Transfer K e f o o o e e := by
  have p := d.spine
  have one := p.unit_left (x:=e) (.inl rfl)
  exact (weight_iff d (origin_pair p o) (origin_form p o) (origin_form p o)
    p.unit one one).mpr rfl

theorem Partial.transfer (d : Partial K e f o) (c : Conserves K e f o)
    (h : EqualLegs K e f o x y) (k : K x x z) : Transfer K e f o x y z e := by
  obtain ⟨w,b⟩ := c
  have p := d.spine
  have one := p.unit_left (x:=e) (.inl rfl)
  have r := b o o (equal_of_pairs d.1 (origin_pair p o) (fun _ => Iff.rfl)) e (d.row o)
  have eq := weight_unique d.1 (origin_pair p o) (origin_form p o) (origin_form p o)
    one r (self_transfer d.1)
  exact eq ▸ b _ _ h _ k

theorem Balanced.unit (d : Balanced K e f o)
    (two : Plus (KernelEdges K) e f e e h)
    (sq : Times (KernelEdges K) e f h h i) (cu : Times (KernelEdges K) e f i h t)
    (k : K e e z) : z=t := by
  have p := d.1.spine
  obtain ⟨g,m⟩ := right_axes p
  have u := p.unit_pair (x:=e) (.inl rfl)
  have hw := d.1.transfer d.2 (equal_of_pairs d.1.1 g m) k
  have hx : Projective.form (KernelEdges K) e true e e h :=
    ⟨_,u,(join_iff p).mpr two⟩
  have hy : Projective.form (KernelEdges K) e true f f h :=
    ⟨_,(m _).mp u,(join_iff p).mpr two⟩
  exact (weight_iff d.1.1 g hx hy (compact_live p d.1.anchor hx) sq cu).mp hw

#print axioms self_transfer
#print axioms Partial.transfer
#print axioms Balanced.unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
