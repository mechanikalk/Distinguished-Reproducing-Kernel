import MarkAgreement

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


theorem common (d : DualTests Q e f o) (m : Matching Q e f) (s : PairedRun Q e f U) :
    ∃ x, Radial Q e x ∧ Intersects Q e U x ∧ (∀ z, Intersects Q e U z → z=x) ∧
      ∀ y, Tracks Q e U y ↔ Radial Q e y ∧ Tag Q y x := by
  obtain ⟨y,h,u⟩ := m.1 U s
  obtain ⟨ry,x,rx,t,v⟩ := (tracks_iff d).mp h
  refine ⟨x,rx,v,?_,?_⟩
  · intro z hz
    obtain ⟨k,tk,kz⟩ := has_track d s hz
    obtain rfl := u k tk
    exact unique d ry (Escape.run_radial d s hz) rx kz t
  intro z
  constructor
  · intro hz
    exact u z hz ▸ And.intro ry t
  rintro ⟨rz,tz⟩
  exact (by_tag d rz rx tz).mpr v

theorem matching_iff (d : DualTests Q e f o) : Matching Q e f ↔ Fibres.Meets Q e f := by
  constructor
  · intro m
    obtain ⟨_,v,_,rv,_,ve⟩ := d.1.geometry.anchor
    obtain ⟨V,w,_⟩ := m.2 v e rv (.inl rfl) ve
    obtain ⟨_,_,h,u,_⟩ := common d m w
    refine ⟨?_,?_,Escape.source_one d w h u⟩
    · intro U s
      obtain ⟨x,_,hit,_⟩ := common d m s
      exact ⟨x,hit⟩
    intro x y rx ry edge
    obtain ⟨U,s,t⟩ := m.2 x y rx ry edge
    have tag : Tag Q x y := .inl edge
    rcases t with a|a
    · exact .inr ⟨U,s,(by_tag d rx ry tag).mp a⟩
    exact .inl ⟨U,s,(by_tag d ry rx (reverse d tag)).mp a⟩
  intro m
  constructor
  · intro U s
    obtain ⟨x,h,u⟩ := exact_hit d m s
    obtain ⟨y,ty,tag⟩ := has_track d s h
    refine ⟨y,ty,?_⟩
    intro z tz
    obtain ⟨rz,k,rk,tk,hk⟩ := (tracks_iff d).mp tz
    obtain rfl := u k hk
    exact unique d rk rz ty.1 (reverse d tk) (reverse d tag)
  intro x y rx ry edge
  have tag : Tag Q x y := .inl edge
  rcases m.2.1 x y rx ry edge with ⟨U,s,h⟩|⟨U,s,h⟩
  · exact ⟨U,s,.inr ((by_tag d ry rx (reverse d tag)).mpr h)⟩
  exact ⟨U,s,.inl ((by_tag d rx ry tag).mpr h)⟩

def MarkTest (K : X → X → X → Prop) (e f o : X) :=
  OrbitSource K e f o ∧ HasReturn (Links K) K e f o ∧
  (∀ x y, K e e x → K e e y → x=y) ∧ Matching (Links K) e f

theorem to_frame : MarkTest K e f o ↔ Fibres.FrameTest K e f o := by
  constructor
  · rintro ⟨s,t,u,h⟩
    exact ⟨s,t,u,(matching_iff s.diagonal.tests).mp h⟩
  rintro ⟨s,t,u,h⟩
  exact ⟨s,t,u,(matching_iff s.diagonal.tests).mpr h⟩

theorem test_iff :
    MarkTest K e f o ↔ ∃ d : DualTests (Links K) e f o,
      let p := d.1.geometry.spine
      let T := Table K (Flag.point (Q:=Links K) (e:=e) (f:=f))
      ∃ j, RealizesKernel (FlagPlane (Links K) e f) (east p) (north p) j T :=
  to_frame.trans Fibres.frame_iff

theorem recover_cells : MarkTest K e f o ↔ Escape.RowTest K e f o :=
  to_frame.trans Escape.test_frame.symm

theorem marks_wlpo (w : MarkTest K e f o) (v : Nat → Bool) :
    (∀ n, v n=false) ∨ ¬ (∀ n, v n=false) :=
  frame_wlpo (to_frame.mp w) v

#print axioms common
#print axioms matching_iff
#print axioms MarkTest
#print axioms to_frame
#print axioms test_iff
#print axioms recover_cells
#print axioms marks_wlpo
end Marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
