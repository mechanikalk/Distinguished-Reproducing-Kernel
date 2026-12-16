import NativeRelationalFrameRecognition

/-! One overlap suffices. Any original incidence whose spread-controlled response reaches the origin fixes the normalization for every pair. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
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

def Overlap (K : X → X → X → Prop) (e f o : X) :=
  ∃ x y, KernelEdges K x y ∧ Walk K e f o x y o

def Retains (K : X → X → X → Prop) (e f o : X) :=
  ∀ M N, Action K o M N → ∀ x u v z, Radial (KernelEdges K) e x →
    M x u → N e v → Walk K e f o x e z → Walk K e f o u v z

variable (d : Frame K e f o)
include d

theorem shared_anchor (v : Overlap K e f o) : Anchor (KernelEdges K) e := by
  obtain ⟨x,y,h,a,t,g,r,_⟩ := v
  have p := d.spine
  have m := Seed.moves p.incidence p.moves
  have k := d.test_iff.mp g
  have j := p.symmetric ((pair_hit p k).mp h)
  obtain ⟨b,s⟩ := m.sum_exists p.origin (.inl rfl) g.1
  obtain rfl := p.pin ((reached_null d s r).mp p.origin)
  exact ⟨_,a,p.origin,g.1,((join_iff p).mpr (m.commute p.origin s)).2.2.2,j⟩

theorem overlap_iff : Overlap K e f o ↔ Anchor (KernelEdges K) e := by
  refine ⟨shared_anchor d,fun a => ?_⟩
  obtain ⟨_,_,hz,rv,h,hit⟩ := id a
  obtain rfl := d.pin hz
  have p := d.spine
  have s := (p.incidence.projective_plus p.moves _ _ _).mp ⟨rv,.inl rfl,zero_axis p.origin,h⟩
  have oo := p.times_zero_left (zero_axis p.origin)
  exact ⟨_,_,hit,scan_walk d ((scan_value p (p.unit_pair rv)
    ((Seed.moves p.incidence p.moves).commute p.origin s) oo oo).mpr rfl)⟩

theorem overlap_reflects : Overlap K e f o ↔ Reflects K e f o := by
  refine (overlap_iff d).trans ⟨fun a => ?_,reflecting_anchor d⟩
  exact (reflects_iff d).mpr fun x y =>
    (scan_edges d.spine a x y).trans ((walk_scan d a).edges x y).symm

theorem overlap_agrees (v : Overlap K e f o) :
    Agree (Walk K e f o) (Dual (KernelEdges K) e true) :=
  fun x y z => (walk_scan d (shared_anchor d v) x y z).trans (scan_dual d.spine x y z)

#print axioms Overlap
#print axioms Retains
#print axioms shared_anchor
#print axioms overlap_iff
#print axioms overlap_reflects
#print axioms overlap_agrees
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
