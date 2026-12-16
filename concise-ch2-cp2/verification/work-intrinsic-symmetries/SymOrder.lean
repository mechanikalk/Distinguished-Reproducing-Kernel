import SymAction
import SymRows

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
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- The same order works for every pair of inputs. -/
theorem label_order (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) :
    Corresponds D (Entries F) (Entries F) ↔
      D e e ∧ (Transport (Entries F) D ∨ Crosses (Entries F) D) := by
  constructor
  · intro g
    refine ⟨((graph_iff r).mp g).2,?_⟩
    rcases axis_action F r s g with same|rev
    · refine .inl ⟨g.1.1,g.1.2,?_⟩
      intro x y u v dx dy z
      obtain ⟨w,dw⟩ := g.1.1 (F x y)
      have eq : F u v=w := (g.2 dx dy dw).mp rfl
      change F x y=z ↔ F u v=z
      rw [eq,same (cell_adjoint F r x y).radial dw]
    refine .inr ⟨g.1.1,g.1.2,?_⟩
    intro x y u v dx dy z
    obtain ⟨w,dw⟩ := g.1.1 (F y x)
    have eq : F v u=w := (g.2 dy dx dw).mp rfl
    have ad := cell_adjoint F r y x
    change F x y=z ↔ F v u=z
    rw [eq,adjoint_unique r.spine (rev ad.radial dw) ad]
  rintro ⟨de,t|t⟩
  · exact (graph_iff r).mpr ⟨Transport.links t,de⟩
  have tab := exact_graph r (Q:=Links (Entries F)) (fun _ _ => Iff.rfl)
  exact (graph_iff r).mpr ⟨Crosses.bridge r.spine r.source.diagonal.tests.1.geometry.anchor
    ((crosses_agree tab).mp t),de⟩

theorem ordered_witness (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) : ∃ x, F x e ≠ F e x := by
  obtain ⟨x,h⟩ := (centre_loop F r).mp (axis_roots F r s).1
  refine ⟨x,fun eq => ?_⟩
  have edge := (zero_cell F r _ _).mp h
  rw [eq] at edge
  exact Polar.clean r.spine r.source.diagonal.tests.1.geometry.anchor _ edge

theorem exclusive (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) : ¬ (Transport (Entries F) D ∧ Crosses (Entries F) D) := by
  rintro ⟨t,c⟩
  obtain ⟨x,h⟩ := ordered_witness F r s
  obtain ⟨u,dx⟩ := t.2.1 x
  obtain ⟨v,de⟩ := t.2.1 e
  exact h ((c.2.2 dx de (F x e)).mp ((t.2.2 dx de _).mpr rfl)).symm

theorem one_cell (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) (g : Corresponds D (Entries F) (Entries F))
    (dx : D x u) (dy : D y v) (ne : F x y ≠ F y x) :
    (Transport (Entries F) D ↔ F x y=F u v) ∧ (Crosses (Entries F) D ↔ F x y=F v u) := by
  have cases := ((label_order F r s).mp g).2
  constructor
  · refine ⟨fun h => (h.2.2 dx dy _).mpr rfl,fun eq => ?_⟩
    exact cases.resolve_right (fun h => ne ((h.2.2 dy dx _).mpr eq.symm).symm)
  refine ⟨fun h => (h.2.2 dx dy _).mpr rfl,fun eq => ?_⟩
  exact cases.resolve_left (fun h => ne ((h.2.2 dy dx _).mpr eq.symm).symm)

#print axioms label_order
#print axioms ordered_witness
#print axioms exclusive
#print axioms one_cell
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
