import PathReuse
import PathDiagonal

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

namespace Driven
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

/- The four points are selected before the path premise is introduced.
   Every finite segment exists unconditionally under Active. -/
theorem sufficient_run (h : ActionFrame.Active K e f o) :
    ∃ x a b c, (∀ m : Nat, ∃ V : Nat → X, V 0=x ∧ ∀ n, n<m →
      K (V n) (input a b c (drive n)) (V n.succ)) ∧
      (Runs K x a b c → Feedback K e f o) := by
  have w := active_frame.mp h
  have d := w.1.diagonal.tests
  have r := (frame_returns.mp w).1
  obtain ⟨_,whole,j,g⟩ := paired_realization w
  obtain ⟨a,ha⟩ := negative_probe g.1 (coef 0)
  obtain ⟨b,hb⟩ := negative_probe g.1 (coef 1)
  obtain ⟨c,hc⟩ := negative_probe g.1 (coef 2)
  obtain ⟨x,hx⟩ := encode g.1 lo.code
  refine ⟨x.point,a.point,b.point,c.point,finite_run h _ _ _ _,?_⟩
  intro v
  have run := diagonal_run r x a b c (seed_partner d g.1 hx)
    (probe_partner d g.1 ha) (probe_partner d g.1 hb) (probe_partner d g.1 hc) v
  have full := one_path whole g hx ha hb hc run
  exact feedback_iff.mpr (solution_iff.mpr (conditions_iff.mpr ⟨d,exact_graph r (fun _ _ => Iff.rfl),j,full⟩))

theorem paths_iff (s : ∀ x a b c, Runs K x a b c) :
    ActionFrame.Active K e f o ↔ Feedback K e f o := by
  refine ⟨fun h => ?_,fun t => active (feedback_iff.mp t)⟩
  obtain ⟨x,a,b,c,_,f⟩ := sufficient_run h
  exact f (s x a b c)

theorem graphs (F : X → X → X) :
    ActionFrame.Active (Entries F) e f o ↔ Feedback (Entries F) e f o :=
  paths_iff (from_tree (of_function F))

#print axioms sufficient_run
#print axioms paths_iff
#print axioms graphs

end Driven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
