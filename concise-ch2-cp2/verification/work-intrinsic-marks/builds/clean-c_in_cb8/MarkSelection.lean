import MarkTest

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


theorem select_marks (F : X → X → X) (s : OrbitSource (Entries F) e f o)
    (v : HasReturn (Links (Entries F)) (Entries F) e f o) (h : Matching (Links (Entries F)) e f) :
    let K := Entries F
    let P := Links K
    let p := s.diagonal.tests.1.geometry.spine
    let π := Flag.point (Q:=P) (e:=e) (f:=f)
    (∀ U, PairedRun P e f U → ∃ z, Intersects P e U z ∧
      (∀ t, Intersects P e U t → t=z) ∧
      (∀ y, Tracks P e U y ↔ Radial P e y ∧ Tag P y z) ∧
      ∀ y a, Escape.ReplyAt K e U y a ↔ F y z = a) ∧
    ∃ G : Flag P e f → Flag P e f → Flag P e f,
      (∀ x y, π (G x y) = F (π x) (π y) ∧ (G x y).partner = F (π y) (π x)) ∧
      Polar.Lift P e π ∧ Agree (Table K π) (Entries G) ∧
      WholeComparison K ∧ WholeComparison (Entries G) ∧ Flow.ClosedTable (Entries G) ∧
      ∃ j, Basis.Full (FlagPlane P e f) (east p) (north p) j ∧
        RealizesKernel (FlagPlane P e f) (east p) (north p) j (Entries G) := by
  intro K P p π
  have d := s.diagonal.tests
  refine ⟨?_,select_function F s v ((matching_iff d).mp h)⟩
  intro U run
  obtain ⟨z,_,hit,only,all⟩ := common d h run
  refine ⟨z,hit,only,all,?_⟩
  intro y a
  exact ⟨fun ⟨_,g,k⟩ => only _ g ▸ k,fun eq => ⟨z,hit,eq⟩⟩

theorem original (F : X → X → X) :
    let K := Entries F
    let P := Links K
    (∃ e f o, OrbitSource K e f o ∧ HasReturn P K e f o ∧ Matching P e f ∧
      Readings.MovesFrame P e f) ↔ Flow.ClosedTable K ∧ WholeComparison K := by
  intro K P
  refine Iff.trans ?_ (Fibres.original_function F)
  constructor
  · rintro ⟨e,f,o,s,v,m,h⟩
    exact ⟨e,f,o,s,v,(matching_iff s.diagonal.tests).mp m,h⟩
  rintro ⟨e,f,o,s,v,m,h⟩
  exact ⟨e,f,o,s,v,(matching_iff s.diagonal.tests).mpr m,h⟩

#print axioms select_marks
#print axioms original
end Marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
