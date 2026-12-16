import AlignReturn
import AlignPartial

/- The exact analytic condition on an unmarked whole comparison. It is
   enough to test existence at printed fast graphs. All the passage
   through operations and preservation of incidence is then forced. -/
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

theorem repaired_full (r : ReturnsAt K e f o) :
    let P := Links K
    Basis.Full P e f i ↔ TwinRepresentative P e f ∧ Restore (meaning P e f i) 1 ∧
      ∀ U, Flow.Printed P e i U → Flow.FastGraph P e U → ∃ x, Flow.End P e U x := by
  intro P
  constructor
  · intro b
    have h := b.intrinsic.inputs
    have g := (restore_grid_tests_iff r.source.diagonal.tests).mp
      (solution_projects.mpr h.membership)
    exact ⟨g.2,g.1,fun _ => b.limits.finish⟩
  rintro ⟨twin,grid,finish⟩
  have h := ((restore_grid_source_iff r.source twin).mp grid).geometry
  have sw := r.spine.sweep
  have a := Basis.intrinsic_iff.mpr h
  exact ⟨a.geometry,a.orbit,a.cover,
    (table_limit_iff (mobile_of_sweep h sw) a.turning).mpr
      ⟨fun {U} => finish U,((continuity_report h).feedback sw).2.2⟩⟩

theorem closed_return_iff :
    Flow.ClosedTable K ∧ WholeComparison K ↔
    ∃ e f o i, let P := Links K
      ReturnsAt K e f o ∧ TwinRepresentative P e f ∧ Restore (meaning P e f i) 1 ∧
      ∀ U, Flow.Printed P e i U → Flow.FastGraph P e U → ∃ x, Flow.End P e U x := by
  constructor
  · rintro ⟨d,w⟩
    obtain ⟨e,f,i,a,g⟩ := closed_compact d (whole_no_pole w)
    obtain ⟨o,r,_⟩ := realization_marks w g
    have ready := (Basis.full_iff.mp a).transfer (realizes_links g)
    exact ⟨e,f,o,i,r,(repaired_full r).mp (Basis.full_iff.mpr ready)⟩
  rintro ⟨e,f,o,i,r,t⟩
  have b := (repaired_full r).mpr t
  exact closed_whole_realized.mpr
    ⟨_,_,_,_,(realization_iff_three r).mpr b.intrinsic.inputs,b.limits⟩

theorem closed_exists_iff :
    (∃ (X : Type) (K : X → X → X → Prop), Flow.ClosedTable K) ↔
    ∃ (Y : Type) (T : Y → Y → Y → Prop), Flow.ClosedTable T ∧ WholeComparison T := by
  constructor
  · rintro ⟨_,_,d⟩
    obtain ⟨_,_,_,_,g,_⟩ := closed_pair d
    exact ⟨_,_,(g true).1,(g true).2.mpr rfl⟩
  exact fun ⟨_,_,d,_⟩ => ⟨_,_,d⟩

theorem realized_partial {T : Y → Y → Y → Prop}
    (w : WholeComparison K) (g : RealizesKernel Q e f i K)
    (v : WholeComparison T) (r : RealizesKernel R l m j' T)
    (xp : EndpointGrid Q e f i R l m j' x p) (yq : EndpointGrid Q e f i R l m j' y q) :
    (Q x y ↔ R p q) ∧ (SameRow Q x y ↔ SameRow R p q) :=
  ⟨realized_incidence w g v r xp yq,
    swept_rows g.1 r.1 (realized_sweep w g) (realized_sweep v r) xp yq⟩

#print axioms repaired_full
#print axioms closed_return_iff
#print axioms closed_exists_iff
#print axioms realized_partial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
