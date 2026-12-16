import NativePencilOrbitLocal
import NativePencilOrbitCompact
import NativePencilOrbitDiagonalSum

/-! Read the additive opposite from the preceding point of a single slide. The compact table forces its contact with the mark. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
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
variable (p : Spine Q e f o)
include p

def Step (Q : X → X → Prop) (e f o : X) :=
  ∃ M a, Slide Q f M ∧ M o e ∧ M a o ∧ Q a e

#print axioms Step

theorem Spine.predecessor (m : Slide Q f M) (u : M o e) (v : M a o) :
    Radial Q e a ∧ IntrinsicSum Q a e o := by
  obtain ⟨k,ck⟩ := p.corner
  obtain ⟨nk,s,_⟩ := p.diagonal ck
  obtain ⟨z,h⟩ := m.onto f
  have ra := (p.low a).mpr (flip (m.along v))
  have grid : Grid Q e f a e z := ⟨ra,.inl rfl,(m.compare p.unit v h).mpr p.high,
    k,k,ck,.inl rfl,ck.1,link (m.along h) ck.2⟩
  have g : Plus Q e f a e o :=
    ⟨zero_axis p.origin,z,k,grid,ck,flip ((m.compare nk u h).mpr s)⟩
  exact ⟨ra,((p.incidence.projective_plus p.moves _ _ _).mpr g).2.2.2⟩

theorem Spine.step_iff : Step Q e f o ↔ Anchor Q e := by
  constructor
  · rintro ⟨_,a,m,u,v,hit⟩
    have g := p.predecessor m u v
    exact ⟨o,a,p.origin,g.1,g.2,hit⟩
  · rintro ⟨j,a,ho,ra,g,hit⟩
    have j_eq := p.pin ho
    subst j
    obtain ⟨_,m,u⟩ := p.local_spine.slide
    obtain ⟨v,h⟩ := m.onto o
    have b := p.predecessor m u h
    have q := Seed.moves p.incidence p.moves
    have plus {z} (rz : Radial Q e z) (d : IntrinsicSum Q z e o) :=
      q.commute p.origin ((p.incidence.projective_plus p.moves _ _ _).mp
        ⟨rz,.inl rfl,zero_axis p.origin,d⟩)
    exact ⟨_,v,m,u,h,q.cancel p.origin (plus ra g) (plus b.1 b.2) ▸ hit⟩

theorem Spine.compact_step (edge : ∀ x, KernelEdges K x e → Q x e)
    (row : ∀ y, ∃ z, K o y z) (column : ∀ x, ∃ z, K x e z)
    (mirror : Reflects Q e f K true) : Step Q e f o :=
  p.step_iff.mpr (p.anchor_from_column edge row column mirror (fun h => p.double_zero h))

#print axioms Spine.predecessor
#print axioms Spine.step_iff
#print axioms Spine.compact_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
