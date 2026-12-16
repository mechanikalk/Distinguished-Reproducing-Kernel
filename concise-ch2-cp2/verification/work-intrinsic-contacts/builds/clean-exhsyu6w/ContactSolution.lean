import ContactCriterion
import ContactRational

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

namespace ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

theorem base_recovery (w : Conditions K e f o) :
    let Q := Links K
    let A := RowQuadrance Q e f o
    ReturnsAt K e f o ∧ WholeComparison K ∧ Readings.Distinguishes Q e A ∧
      Comparable Q e A ∧ Readings.Recurrent Q e A ∧ Readings.Contacts Q e A ∧
      (Readings.MovesFrame Q e f ↔ TwinRepresentative Q e f) ∧
      ((∃ i, Basis.Full Q e f i) ↔ Readings.MovesFrame Q e f) := by
  obtain ⟨s,v,one,u,c⟩ := w
  have r := orbit_selection.mpr ⟨s,v,one⟩
  have d := s.diagonal.tests
  have g : RowGraph (Links K) e f o (RowQuadrance (Links K) e f o) :=
    .inl fun _ _ _ => Iff.rfl
  exact ⟨r,comparison_one.mpr ⟨_,_,_,r⟩,plane_distinguishes d g u c,
    plane_comparable d g u c,unit_recurrent d.1.geometry s.diagonal.order g u,contacts_of_columns c,
    same_points_twin d g u c,same_points_iff d g u c⟩

/- Each of the three arguments, including the output, projects by
   the same function. The graph on flags is literally the pullback of K. -/
theorem reproduce (w : Conditions K e f o) :
    let P := Links K
    let π : Flag P e f → X := Flag.point
    let T := Table K π
    Polar.Lift P e π ∧ WholeComparison K ∧
    Flow.ClosedTable T ∧ WholeComparison T ∧
      ∃ a b i, Basis.Full (FlagPlane P e f) a b i ∧ RealizesKernel (FlagPlane P e f) a b i T := by
  intro P π T
  obtain ⟨d,eq,i,b⟩ := conditions_iff.mp w
  have h := d.1.geometry
  have p := h.spine
  have a := (full_kernel b).2
  have v : RealizesKernel (FlagPlane P e f) (east p) (north p) i T := by
    refine ⟨a.1,?_⟩
    intro x y z
    exact (eq (π x) (π y) (π z)).trans
      (((dual_on_flags p h.anchor true x y z).symm).trans (a.2 x y z))
  have both := closed_whole_realized.mpr ⟨_,_,_,_,v,b.limits⟩
  exact ⟨flag_lift p,(base_recovery w).2.1,both.1,both.2,_,_,_,b,v⟩

theorem existence_iff :
    (∃ (X : Type) (K : X → X → X → Prop) (e f o : X), Conditions K e f o) ↔
    (∃ (Y : Type) (T : Y → Y → Y → Prop), Flow.ClosedTable T ∧ WholeComparison T) := by
  constructor
  · rintro ⟨_,_,_,_,_,w⟩
    obtain ⟨_,_,d,v,_⟩ := reproduce w
    exact ⟨_,_,d,v⟩
  rintro ⟨Y,T,d,v⟩
  obtain ⟨a,b,c,w,_⟩ := (original_iff T).mpr ⟨d,v⟩
  exact ⟨Y,T,a,b,c,w⟩

theorem conditions_wlpo (w : Conditions K e f o) (v : Nat → Bool) :
    (∀ n, v n=false) ∨ ¬ (∀ n, v n=false) := by
  obtain ⟨_,_,_,whole,_,_,_,_,r⟩ := reproduce w
  exact realization_wlpo whole r v

#print axioms base_recovery
#print axioms reproduce
#print axioms existence_iff
#print axioms conditions_wlpo
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
