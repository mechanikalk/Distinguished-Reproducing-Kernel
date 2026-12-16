import FibreClosure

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

namespace Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

theorem function_frame (F : X → X → X) (s : OrbitSource (Entries F) e f o)
    (v : HasReturn (Links (Entries F)) (Entries F) e f o) (h : Meets (Links (Entries F)) e f) :
    FrameTest (Entries F) e f o :=
  ⟨s,v,fun _ _ a b => Eq.trans (Eq.symm a) b,h⟩

/- The reconstructed operation is evaluated by F in both orders.
   There are no candidate models or previously chosen coordinates. -/
theorem select_function (F : X → X → X) (s : OrbitSource (Entries F) e f o)
    (v : HasReturn (Links (Entries F)) (Entries F) e f o) (h : Meets (Links (Entries F)) e f) :
    let P := Links (Entries F)
    let p := s.diagonal.tests.1.geometry.spine
    let π := Flag.point (Q:=P) (e:=e) (f:=f)
    ∃ G : Flag P e f → Flag P e f → Flag P e f,
      (∀ x y, π (G x y) = F (π x) (π y) ∧ (G x y).partner = F (π y) (π x)) ∧
      Polar.Lift P e π ∧ Agree (Table (Entries F) π) (Entries G) ∧
      WholeComparison (Entries F) ∧ WholeComparison (Entries G) ∧ Flow.ClosedTable (Entries G) ∧
      ∃ j, Basis.Full (FlagPlane P e f) (east p) (north p) j ∧
        RealizesKernel (FlagPlane P e f) (east p) (north p) j (Entries G) := by
  intro P p π
  have w := function_frame F s v h
  have r := (frame_returns.mp w).1
  let G := flag_function F r
  have eq := flag_entries F r
  obtain ⟨j,a,b,c,g,_,_,_,_,_,_,applyCols⟩ := three_columns w
  obtain ⟨full,_⟩ := applyCols (entries_read F _) (entries_read F _) (entries_read F _)
  have real : RealizesKernel (FlagPlane P e f) (east p) (north p) j (Entries G) :=
    ⟨g.1,fun x y z => (eq x y z).symm.trans (g.2 x y z)⟩
  have both := closed_whole_realized.mpr ⟨_,_,_,_,real,full.limits⟩
  exact ⟨G,fun _ _ => ⟨rfl,rfl⟩,flag_lift p,eq,comparison_one.mpr ⟨_,_,_,r⟩,
    both.2,both.1,j,full,real⟩

/- One marked test forces the full unpaired scalar recurrence law and
   the earlier column test, at precisely these marks. -/
theorem recover_streams (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    let P := Links (Entries F)
    Meets P e f ↔ UnitStreams P e ∧ Columns P e f (RowQuadrance P e f o) := by
  intro P
  obtain ⟨s,v,one⟩ := orbit_selection.mp r
  exact ⟨fun h => ((Fibres.function_iff F).mp ⟨s,v,h⟩).2.2.2,
    fun u => (conditions_frame (K:=Entries F) (o:=o) ⟨s,v,one,u⟩).2.2.2⟩

theorem original_function (F : X → X → X) :
    let K := Entries F
    let P := Links K
    (∃ e f o, OrbitSource K e f o ∧ HasReturn P K e f o ∧ Meets P e f ∧
      Readings.MovesFrame P e f) ↔ Flow.ClosedTable K ∧ WholeComparison K := by
  intro K P
  apply Iff.trans _ (ContactsTest.original_iff K)
  constructor
  · rintro ⟨e,f,o,s,v,h,m⟩
    exact ⟨e,f,o,(Fibres.function_iff F).mp ⟨s,v,h⟩,m⟩
  rintro ⟨e,f,o,w,m⟩
  obtain ⟨s,v,h⟩ := (Fibres.function_iff F).mpr w
  exact ⟨e,f,o,s,v,h,m⟩

#print axioms function_frame
#print axioms select_function
#print axioms recover_streams
#print axioms original_function
end Fibres
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
