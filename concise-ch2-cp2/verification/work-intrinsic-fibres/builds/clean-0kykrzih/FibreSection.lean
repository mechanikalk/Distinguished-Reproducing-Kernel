import FibreRepeat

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

/- Given a way of pairing points, the pairing defines a section of
   projection which preserves the operation. It is forced on every
   output even when it is left unspecified elsewhere. -/
theorem section_of_twin (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (twin : TwinRepresentative (Links (Entries F)) e f) :
    let P := Links (Entries F)
    let G := flag_function F r
    ∃ σ : X → Flag P e f, (∀ x, (σ x).point=x) ∧
      (∀ x y, G (σ x) (σ y) = σ (F x y)) ∧
      ∀ x y, σ (G x y).point = G x y := by
  intro P G
  obtain ⟨g,_,_,_,t⟩ := twin
  let σ : X → Flag P e f := fun x => ⟨x,g x,t x⟩
  have eq := flag_entries F r
  exact ⟨σ,fun _ => rfl,fun x y => (eq (σ x) (σ y) (σ (F x y))).mp rfl,
    fun x y => ((eq x y (σ (G x y).point)).mp rfl).symm⟩

/- After one passage to paired points a new pass always has a section.
   The first projection of that section is literally the identity. -/
theorem second_section (F : X → X → X) (w : FrameTest (Entries F) e f o) :
    let p := w.1.diagonal.tests.1.geometry.spine
    let G := flag_function F (frame_returns.mp w).1
    let P := Links (Entries G)
    ∃ r : ReturnsAt (Entries G) (east p) (north p) (center p),
      let H := flag_function G r
      ∃ σ : Flag (Links (Entries F)) e f → Flag P (east p) (north p),
        (∀ x, (σ x).point=x) ∧ (∀ x y, H (σ x) (σ y) = σ (G x y)) ∧
        ∀ x y, σ (H x y).point = H x y := by
  intro p G P
  obtain ⟨v,twin,_⟩ := repeat_frame F w
  exact ⟨(frame_returns.mp v).1,section_of_twin G _ twin⟩

#print axioms section_of_twin
#print axioms second_section
end Fibres
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
