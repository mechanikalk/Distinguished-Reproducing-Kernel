import ReadingSelection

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
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Prior to either scalar return test the recovered incidence already yields
   a full pair. The tests decide whether the input table equals its compact member. -/
theorem before_return (s : OrbitSource K e f o) (g : RowGraph (Links K) e f o A)
    (act : MovesFrame (Links K) e f) (dist : Distinguishes (Links K) e A)
    (again : Recurrent (Links K) e A) (keep : Contacts (Links K) e A) :
    let P := Links K
    let T := Dual P e true
    Partners T (Dual P e false) e f o ∧ WholeComparison T ∧
    (∃ i, Basis.Full P e f i ∧ RealizesKernel P e f i T) ∧
    (Agree K T ↔ HasReturn P K e f o ∧ ∀ u v, K e e u → K e e v → u=v) := by
  obtain ⟨i,b⟩ := (Readings.frame_iff s.diagonal.tests g).mp ⟨act,dist,again,keep⟩
  have pair := full_kernel b
  exact ⟨s.canonical.1,pair.1,⟨_,b,pair.2⟩,s.canonical.2.2.2.2.trans
    ⟨fun r => (orbit_selection.mp r).2,fun v => orbit_selection.mpr ⟨s,v⟩⟩⟩

theorem selected_pair (a : Selected K) :
    let P := Links K
    ∃ e f i, Basis.Full P e f i ∧
      (∀ x y z, K x y z ↔ CrossDual P e f true x y z) ∧
      (∀ sign, Flow.ClosedTable (CrossDual P e f sign) ∧
        (WholeComparison (CrossDual P e f sign) ↔ sign=true)) ∧
      (∀ x y z, (CrossAdd P e f x y z ↔ Plus P e f x y z) ∧
        (CrossMul P e f x y z ↔ Times P e f x y z)) ∧
      (∀ sign x y z,
        (CrossQuadrance P e f sign x y z ↔ NativeIncidenceDiagram.Quadrance P e f sign x y z) ∧
        (CrossSpread P e f sign x y z ↔ NativeIncidenceDiagram.Spread P e f sign x y z)) := by
  obtain ⟨e,f,i,b,g⟩ := cross_compact_iff.mp ((selection K).mp a)
  have h := b.intrinsic.inputs
  have sw := full_sweep b
  exact ⟨e,f,i,b,g,fun s => ⟨(cross_signed b s).1,(cross_signed b s).2.2.2⟩,
    fun _ _ _ => ⟨cross_add_iff h sw,cross_mul_iff h sw⟩,
    fun _ _ _ _ => ⟨cross_quadrance_iff h sw,cross_spread_iff h sw⟩⟩


theorem selected_unique {T : Y → Y → Y → Prop} (a : Selected K) (b : Selected T) :
    ∃ G : X → Y → Prop, (∀ x, ∃ p, G x p) ∧ (∀ p, ∃ x, G x p) ∧
      ∀ x y z p q t, G x p → G y q → G z t → (K x y z ↔ T p q t) := by
  obtain ⟨d,w⟩ := (selection K).mp a
  obtain ⟨c,v⟩ := (selection T).mp b
  exact compact_unique d w c v

#print axioms before_return
#print axioms selected_pair
#print axioms selected_unique
end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
