import EscapeReplayRows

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

namespace Escape
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

def RowTest (K : X → X → X → Prop) (e f o : X) :=
  OrbitSource K e f o ∧ HasReturn (Links K) K e f o ∧
  (∀ x y, K e e x → K e e y → x=y) ∧ EdgeReturn K e f

theorem test_frame : RowTest K e f o ↔ Fibres.FrameTest K e f o := by
  constructor
  · rintro ⟨s,v,one,h⟩
    exact ⟨s,v,one,force_meets (orbit_selection.mpr ⟨s,v,one⟩) h⟩
  rintro ⟨s,v,one,h⟩
  exact ⟨s,v,one,(edge_iff (orbit_selection.mpr ⟨s,v,one⟩)).mpr h⟩

theorem test_iff :
    RowTest K e f o ↔ ∃ d : DualTests (Links K) e f o,
      let p := d.1.geometry.spine
      let T := Table K (Flag.point (Q:=Links K) (e:=e) (f:=f))
      ∃ j, RealizesKernel (FlagPlane (Links K) e f) (east p) (north p) j T :=
  test_frame.trans Fibres.frame_iff

theorem outputs (w : RowTest K e f o) (U : X → X → Prop) (u : PairedRun (Links K) e f U) :
    ∃ z, Radial (Links K) e z ∧ Intersects (Links K) e U z ∧
      ∀ y a, ReplyAt K e U y a ↔ K y z a := by
  obtain ⟨r,h⟩ := frame_returns.mp (test_frame.mp w)
  exact all_rows r h u

theorem select_rows (F : X → X → X) (s : OrbitSource (Entries F) e f o)
    (v : HasReturn (Links (Entries F)) (Entries F) e f o) (h : EdgeReturn (Entries F) e f) :
    let K := Entries F
    let P := Links K
    let p := s.diagonal.tests.1.geometry.spine
    let π := Flag.point (Q:=P) (e:=e) (f:=f)
    (∀ U, PairedRun P e f U → ∃ z, Intersects P e U z ∧
      ∀ y a, ReplyAt K e U y a ↔ F y z = a) ∧
    ∃ G : Flag P e f → Flag P e f → Flag P e f,
      (∀ x y, π (G x y) = F (π x) (π y) ∧ (G x y).partner = F (π y) (π x)) ∧
      Polar.Lift P e π ∧ Agree (Table K π) (Entries G) ∧
      WholeComparison K ∧ WholeComparison (Entries G) ∧ Flow.ClosedTable (Entries G) ∧
      ∃ j, Basis.Full (FlagPlane P e f) (east p) (north p) j ∧
        RealizesKernel (FlagPlane P e f) (east p) (north p) j (Entries G) := by
  intro K P p π
  have w : RowTest K e f o := ⟨s,v,fun _ _ a b => Eq.trans (Eq.symm a) b,h⟩
  refine ⟨?_,select_function F s v (test_frame.mp w).2.2.2⟩
  intro U t
  obtain ⟨z,_,hit,ans⟩ := outputs w U t
  exact ⟨z,hit,ans⟩

theorem rows_wlpo (w : RowTest K e f o) (v : Nat → Bool) :
    (∀ n, v n=false) ∨ ¬ (∀ n, v n=false) :=
  frame_wlpo (test_frame.mp w) v

#print axioms RowTest
#print axioms test_frame
#print axioms test_iff
#print axioms outputs
#print axioms select_rows
#print axioms rows_wlpo
end Escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
