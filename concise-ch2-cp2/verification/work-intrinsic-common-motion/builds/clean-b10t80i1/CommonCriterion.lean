import CommonMirror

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

namespace Common
open EdgeTest
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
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

variable {F : X → X → X}

theorem restore (r : ReturnsAt K e f o) (p : Focus K e o)
    (hits : ∀ U, Script (Links K) e U → ∃ z, Intersects (Links K) e U z) :
    Conditions K e f o := by
  have m : Fibres.Meets (Links K) e f := by
    refine ⟨?_,fun _ _ => ActionFrame.coverage r p,(germ_iff r).mp (ActionFrame.regular r p)⟩
    intro U run
    have d := r.source.diagonal.tests
    have tr := (MotionTest.trace_iff d).mpr ((axis_run d).mpr run)
    exact hits U ⟨tr.1,tr.2.1⟩
  exact Driven.complete_hits ((ActionFrame.criterion K).mpr ⟨r,m⟩) hits

theorem criterion (K : X → X → X → Prop) :
    DatumTest K e f o ↔ ReturnsAt K e f o ∧ Fibres.Meets (Links K) e f ∧
      TwinRepresentative (Links K) e f ∧
      ∀ U, Script (Links K) e U → Agree K (Redo K e U) := by
  constructor
  · rintro ⟨h,t,g,m⟩
    have r := local_geometry h g t
    obtain ⟨tw,hits⟩ := Common.extract r h m
    have sol := restore r (focus_from_twin r h tw) hits
    obtain ⟨_,meet,back⟩ := (Driven.criterion K).mp (Driven.solution_iff.mpr sol)
    exact ⟨r,meet,tw,back⟩
  rintro ⟨r,meet,tw,back⟩
  have act := (ActionFrame.criterion K).mpr ⟨r,meet⟩
  have h := unpair r act.1
  exact ⟨h,(local_of_swap act.2.1).2,r.2,moving_back r h tw back⟩

theorem edges : DatumTest K e f o ↔ EdgeDatum K e f o ∧ TwinRepresentative (Links K) e f := by
  apply (Common.criterion K).trans
  constructor
  · rintro ⟨r,m,t,b⟩
    exact ⟨(EdgeTest.criterion K).mpr ⟨r,m,b⟩,t⟩
  rintro ⟨p,t⟩
  obtain ⟨r,m,b⟩ := (EdgeTest.criterion K).mp p
  exact ⟨r,m,t,b⟩

theorem solution : DatumTest K e f o ↔
    Conditions K e f o ∧ Readings.MovesFrame (Links K) e f := by
  have step (w : Conditions K e f o) :
      Readings.MovesFrame (Links K) e f ↔ TwinRepresentative (Links K) e f := by
    obtain ⟨s,_,_,u,c⟩ := w
    exact same_points_twin s.diagonal.tests (.inl fun _ _ _ => Iff.rfl) u c
  apply (Common.criterion K).trans
  constructor
  · rintro ⟨r,m,t,b⟩
    have w := Driven.complete ((Driven.criterion K).mpr ⟨r,m,b⟩)
    exact ⟨w,(step w).mpr t⟩
  rintro ⟨w,m⟩
  obtain ⟨r,u,b⟩ := (Driven.criterion K).mp (Driven.solution_iff.mpr w)
  exact ⟨r,u,(step w).mp m,b⟩

theorem original (K : X → X → X → Prop) :
    (∃ e f o, DatumTest K e f o) ↔ Flow.ClosedTable K ∧ WholeComparison K := by
  apply Iff.trans _ (original_iff K)
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => solution

theorem full (p : DatumTest K e f o) : ∃ i, Basis.Full (Links K) e f i := by
  obtain ⟨⟨s,_,_,u,c⟩,m⟩ := solution.mp p
  exact (columns_iff s.diagonal.tests (.inl fun _ _ _ => Iff.rfl)).mp ⟨m,u,c⟩

#print axioms restore
#print axioms criterion
#print axioms edges
#print axioms solution
#print axioms original
#print axioms full

end Common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
