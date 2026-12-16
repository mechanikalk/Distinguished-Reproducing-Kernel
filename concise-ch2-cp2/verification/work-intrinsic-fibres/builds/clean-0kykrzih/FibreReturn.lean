import FibreSelection
import FibreSection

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

/- The same operation and the same frame return after taking a
   section. The universal part also fixes outputs outside its image. -/
theorem return_section (F : X → X → X) (w : FrameTest (Entries F) e f o) :
    let p := w.1.diagonal.tests.1.geometry.spine
    let G := flag_function F (frame_returns.mp w).1
    let T := Entries G
    let P := Links T
    ∃ v : FrameTest T (east p) (north p) (center p),
      let H := flag_function G (frame_returns.mp v).1
      TwinRepresentative P (east p) (north p) ∧
      (∃ j, Basis.Full P (east p) (north p) j) ∧
      (∃ σ : Flag (Links (Entries F)) e f → Flag P (east p) (north p),
        (∀ x, (σ x).point=x) ∧ (∀ x y, H (σ x) (σ y) = σ (G x y)) ∧
        ∀ x y, σ (H x y).point = H x y) ∧
      WholeComparison T ∧ Flow.ClosedTable T := by
  intro p G T P
  obtain ⟨v,twin,j,b⟩ := repeat_frame F w
  have r := (frame_returns.mp v).1
  have real := (realization_iff_three r).mpr b.intrinsic.inputs
  have both := closed_whole_realized.mpr ⟨_,_,_,_,real,b.limits⟩
  exact ⟨v,twin,⟨j,b⟩,section_of_twin G r twin,both.2,both.1⟩

theorem function_existence :
    (∃ (X : Type) (F : X → X → X) (e f o : X), FrameTest (Entries F) e f o) ↔
      ∃ (Y : Type) (G : Y → Y → Y), Flow.ClosedTable (Entries G) ∧ WholeComparison (Entries G) := by
  constructor
  · rintro ⟨X,F,e,f,o,w⟩
    obtain ⟨_,_,_,_,whole,ct⟩ := return_section F w
    exact ⟨_,_,ct,whole⟩
  rintro ⟨Y,G,ct,whole⟩
  obtain ⟨a,b,c,w,_⟩ := (ContactsTest.original_iff _).mpr ⟨ct,whole⟩
  exact ⟨Y,G,a,b,c,conditions_frame w⟩

theorem unique_function {F : X → X → X} {G : Y → Y → Y}
    (a : FrameTest (Entries F) e f o) (b : FrameTest (Entries G) l m p) :
    ∃ R : X → Y → Prop, (∀ x, ∃ u, R x u) ∧ (∀ u, ∃ x, R x u) ∧
      ∀ x y u v, R x u → R y v →
        (∀ z t, R z t → (F x y=z ↔ G u v=t)) ∧ R (F x y) (G u v) ∧
        (∀ z, R z (G u v) → z=F x y) ∧ ∀ t, R (F x y) t → t=G u v :=
  unique_outputs ((readable_iff (entries_read F)).mp a) ((readable_iff (entries_read G)).mp b)

#print axioms return_section
#print axioms function_existence
#print axioms unique_function
end Fibres
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
