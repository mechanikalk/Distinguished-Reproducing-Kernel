import ActionLabels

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

namespace ActionFrame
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

theorem forced_graph (a : Active K e f o) (b : Active L e i j)
    (same : Equivalent (Links K) (Links L)) : Agree K L :=
  orbit_same_graph ((ActionFrame.criterion K).mp a).1 ((ActionFrame.criterion L).mp b).1 same

theorem marks (a : Active K e f o) (b : Active K i j k) : e=i ∧ o=k := by
  have r := ((ActionFrame.criterion K).mp a).1
  have s := ((ActionFrame.criterion K).mp b).1
  exact ⟨(s.source.unit_only e).mp ((r.source.unit_only e).mpr rfl),s.spine.pin r.spine.origin⟩

/- The domain is arbitrary and the input is a relation. In particular
   its outputs are neither supplied as functions nor presumed unique. -/
theorem select_relation (K : X → X → X → Prop) (h : Active K e f o) :
    let P := Links K
    (∀ x y, AxisValue P e (K x y)) ∧
    (∀ x y z, K x y z ↔ Dual P e true x y z) ∧
    (∀ U, MotionTest.Trace P e U → Agree K (Redo K e U)) ∧
    (∀ L : X → X → X → Prop, ∀ i j, Active L e i j → Equivalent P (Links L) → Agree K L) ∧
    (∀ i j k, Active K i j k → e=i ∧ o=k) ∧
    WholeComparison K ∧ IntrinsicChart K e f o ∧ PointLogic K ∧ Agree K (HeightTable K) ∧
    CentreRoots K ∧
    (∃ i j, i≠j ∧ Plus P e f i j o ∧ Adjoint P e f i j ∧
      PlaneAt P e f o i e ∧ PlaneAt P e f o j e ∧
      (∀ a, (∃ x, Radial P e x ∧ K x e a ∧ ∃ b, K e x b ∧ K a b o) ↔ a=i ∨ a=j) ∧
      ∀ x y a b, K x y a → K y x b → (K a b o ↔ a=i ∨ a=j)) ∧
    ∃ d : DualTests P e f o,
      let p := d.1.geometry.spine
      let T := Table K (Flag.point (Q:=P) (e:=e) (f:=f))
      WholeComparison T ∧ ∃ j, RealizesKernel (FlagPlane P e f) (east p) (north p) j T := by
  intro P
  obtain ⟨r,m⟩ := (ActionFrame.criterion K).mp h
  have w := active_frame.mp h
  obtain ⟨whole,wholeT,real⟩ := paired_realization w
  obtain ⟨_,tr⟩ := report_trace h.1
  have roots := roots_trace r tr
  exact ⟨value r,exact_graph r (fun _ _ => Iff.rfl),fun _ => restored r m,
    fun _ _ _ a => forced_graph h a,fun _ _ _ => marks h,whole,r.source.intrinsic_chart,
    r.source.point_logic,r.source.height_iff.mpr r,roots,two_phases r roots,
    w.1.diagonal.tests,wholeT,real⟩

/- This consequence applies even before a choice of evaluators for
   the columns, or a global operation on the carrier, has been made. -/
theorem consequence (a : Active K e f o) (bits : Nat → Bool) :
    (∀ n, bits n=false) ∨ ¬ (∀ n, bits n=false) :=
  frame_wlpo (active_frame.mp a) bits

#print axioms forced_graph
#print axioms marks
#print axioms select_relation
#print axioms consequence

end ActionFrame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
