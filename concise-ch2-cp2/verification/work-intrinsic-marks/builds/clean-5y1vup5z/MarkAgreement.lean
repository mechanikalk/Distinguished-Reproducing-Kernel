import MarkLocal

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


theorem has_track (d : DualTests Q e f o) (s : PairedRun Q e f U)
    (a : Intersects Q e U x) : ∃ y, Tracks Q e U y ∧ Tag Q y x := by
  have rx := Escape.run_radial d s a
  obtain ⟨y,ry,t⟩ := total d rx
  exact ⟨y,(by_tag d ry rx (reverse d t)).mpr a,reverse d t⟩

/- Agreement on one actual run propagates to all runs. -/
theorem propagate (d : DualTests Q e f o) (s : PairedRun Q e f U)
    (a : Tracks Q e U y) (one : ∀ z, Tracks Q e U z → z=y) :
    ∀ V, PairedRun Q e f V → ∀ z w, Tracks Q e V z → Tracks Q e V w → z=w := by
  obtain ⟨ry,x,rx,t,v⟩ := (tracks_iff d).mp a
  have un : ∀ z, Intersects Q e U z → z=x := by
    intro z hz
    obtain ⟨k,tk,kz⟩ := has_track d s hz
    obtain rfl := one k tk
    exact unique d ry (Escape.run_radial d s hz) rx kz t
  have sep := Escape.source_one d s v un
  intro V run z w az aw
  obtain ⟨rz,b,rb,tb,hb⟩ := (tracks_iff d).mp az
  obtain ⟨rw,c,_,tc,hc⟩ := (tracks_iff d).mp aw
  obtain rfl := Escape.at_most_one d sep run hb hc
  exact unique d rb rz rw (reverse d tb) (reverse d tc)

def Matching (Q : X → X → Prop) (e f : X) :=
  (∀ U, PairedRun Q e f U → ∃ y, Tracks Q e U y ∧ ∀ z, Tracks Q e U z → z=y) ∧
  ∀ x y, Radial Q e x → Radial Q e y → Q x y →
    ∃ U, PairedRun Q e f U ∧ (Tracks Q e U x ∨ Tracks Q e U y)

theorem one_iff (d : DualTests Q e f o) :
    Matching Q e f ↔
      (∃ U y, PairedRun Q e f U ∧ Tracks Q e U y ∧ ∀ z, Tracks Q e U z → z=y) ∧
      (∀ U, PairedRun Q e f U → ∃ y, Tracks Q e U y) ∧
      ∀ x y, Radial Q e x → Radial Q e y → Q x y →
        ∃ U, PairedRun Q e f U ∧ (Tracks Q e U x ∨ Tracks Q e U y) := by
  constructor
  · rintro ⟨each,pairs⟩
    obtain ⟨_,v,_,rv,_,ve⟩ := d.1.geometry.anchor
    obtain ⟨V,w,_⟩ := pairs v e rv (.inl rfl) ve
    obtain ⟨y,a,u⟩ := each V w
    refine ⟨⟨V,y,w,a,u⟩,?_,pairs⟩
    intro U s
    obtain ⟨z,t,_⟩ := each U s
    exact ⟨_,t⟩
  rintro ⟨⟨V,y,w,a,u⟩,each,pairs⟩
  refine ⟨?_,pairs⟩
  intro U s
  obtain ⟨z,t⟩ := each U s
  exact ⟨z,t,fun k h => propagate d w a u U s k z h t⟩

#print axioms has_track
#print axioms propagate
#print axioms Matching
#print axioms one_iff
end Marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
