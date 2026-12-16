import NativeIntrinsicTestSaturation
import NativeIntrinsicTestSymmetry

/-! Start with one binary incidence relation. The section and motion tests use neither a numerical table nor preassigned operations. A return along one pencil calibrates the unit. -/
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
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def ContactSlide (Q : X → X → Prop) (e f o : X) :=
  ∃ M r, AlongPencil Q f M ∧ M o e ∧ M r o ∧ Q r e

def PlaneTests (Q : X → X → Prop) (e f o : X) :=
  Origin Q o ∧ (∀ {x y}, Q x y → Q y x) ∧ Thin Q ∧ TwoSections Q e f o ∧
    ExchangeAxes Q e f ∧ Sweep Q e ∧ ContactSlide Q e f o

theorem PlaneTests.geometry (g : PlaneTests Q e f o) : FactorGeometry Q e f o := by
  obtain ⟨ho,sy,thin,sec,ax,sweep,M,r,m,start,last,hit⟩ := g
  have ne : ¬ Origin Q e := fun h => h _ (sy hit)
  obtain ⟨_,b,ef,_⟩ := id ax
  have nf : ¬ Origin Q f := fun h => ne ((b.origin ef).mpr h)
  have read := section_resolve ho ne nf sec ax
  have rot := slice_rotation ho sy ax ne (m.stays start) read thin sweep
  have p := offset_spine ⟨ho,fun _ t => sy t,ax,rot,read⟩ ne ⟨M,r,m,start,last⟩
  exact spine_geometry p ⟨o,r,ho,(p.low r).mpr (flip (m.stays last)),
    negate_reverse p (along_adds p nf m start last),hit⟩

theorem plane_tests (h : FactorGeometry Q e f o) : PlaneTests Q e f o := by
  have p := h.spine
  obtain ⟨_,r,_,rr,_,hit⟩ := h.anchor
  obtain ⟨_,m,me⟩ := p.axis_slide (.inl rfl)
  exact ⟨p.origin,p.symmetric,p.thin,two_sections p,p.exchange,p.sweep,
    _,r,slide_relation m,me,(slide_hit p h.anchor m me rr).mp hit,hit⟩

theorem plane_geometry_iff : PlaneTests Q e f o ↔ FactorGeometry Q e f o :=
  ⟨PlaneTests.geometry,plane_tests⟩

theorem plane_from_graph (g : ReadingTests A e f o) : PlaneTests (Mutual A) e f o :=
  plane_tests g.geometry

theorem plane_symmetries (g : PlaneTests Q e f o) (vA : RowGraph Q e f o A)
    (D : X → X → Prop) : Transport A D ↔ Bridge Q Q D ∧ CentralLabels A D o :=
  marked_symmetry g.geometry vA D

theorem saturated_tests (g : ReadingTests A e f o) : Saturated A o :=
  fun D d c => (plane_symmetries (plane_from_graph g) g.graph D).mpr ⟨d,c⟩

theorem origin_iff : OriginTests A e f o ↔ ReadingTests A e f o :=
  ⟨OriginTests.reading,fun g => origin_of_tests g (saturated_tests g)⟩

theorem plane_readings (g : PlaneTests Q e f o) :
    OriginTests (RowQuadrance Q e f o) e f o ∧ OriginTests (RowSpread Q e f o) e f o :=
  ⟨origin_iff.mpr (graph_tests g.geometry (.inl fun _ _ _ => Iff.rfl)),
   origin_iff.mpr (graph_tests g.geometry (.inr fun _ _ _ => Iff.rfl))⟩

#print axioms ContactSlide
#print axioms PlaneTests
#print axioms PlaneTests.geometry
#print axioms plane_tests
#print axioms plane_geometry_iff
#print axioms plane_from_graph
#print axioms plane_symmetries
#print axioms saturated_tests
#print axioms origin_iff
#print axioms plane_readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
