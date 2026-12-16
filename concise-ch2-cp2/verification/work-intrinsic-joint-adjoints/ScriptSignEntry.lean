import ScriptSignModels
import ScriptSignLaw

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)


open Positive ReversalAxis
variable {D M N U V : X → X → Prop}

/-- No marks in the input or the three equivalent tests. A fresh
    transformation, a fresh point, and factorization of all the
    linked actions have the same content on a returned table. -/
theorem script_sign_unmarked (w : WholeComparison K) :
    (script_sign_history K ↔ ∃ x, script_sign_growth K x) ∧
    (script_sign_history K ↔ ∀ M N, LinkedPair K M N →
      ∃ A B, LinkedPair K A B ∧
      (∀ x y, Chain A A x y ↔ SaturateRows (Links K) M x y) ∧
      (∀ x y, Chain B B x y ↔ SaturateRows (Links K) N x y)) := by
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  exact ⟨(script_sign_history_iff r).trans (script_sign_some r).symm,
    (script_sign_history_iff r).trans (script_sign_whole r)⟩

/-- One returned table can have several sets of marks. Every
    admissible marking then gives solutions of all quadratics. -/
theorem script_sign_split (history : script_sign_history K) (r : ReturnsAt K e f o)
    (a b c : X) (ra : Radial (Links K) e a) (na : ¬ Origin (Links K) a)
    (rb : Radial (Links K) e b) (rc : Radial (Links K) e c) :
    let Q := Links K
    ∃ u v t w g, Radial Q e u ∧ Radial Q e v ∧
      Plus Q e f u v t ∧ Times Q e f a t w ∧ Plus Q e f b w o ∧
      Times Q e f u v g ∧ Times Q e f a g c ∧
      ∀ x, (∃ i l j k, Times Q e f x x i ∧ Times Q e f a i l ∧ Times Q e f b x j ∧
        Plus Q e f l j k ∧ Plus Q e f k c o) ↔ x=u ∨ x=v :=
  script_sign_quadratic_general r ((script_sign_history_iff r).mp history) a b c ra na rb rc

/-- The repeated script supplies all conclusions without a
    uniqueness, numerical bound or search principle hypothesis. -/
theorem script_sign_entry (law : Repeat.Law K e f o) :
    WholeComparison K ∧ script_sign_history K ∧
    (∀ x, ¬ Origin (Links K) x → script_sign_growth K x) ∧
    UnitCoverage (Links K) ∧ ordered_cycle K ∧
    (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
    VerifiedBit K (script_sign_history K) ∧
    Range.Early K (∀ x, Radial (Links K) e x → ∃ y, Times (Links K) e f y y x) := by
  have r := ((Repeat.criterion K).mp law).1
  obtain ⟨history,bit,_⟩ := script_sign_law law
  have joint := script_sign_joint law
  exact ⟨datum_full r.datum,history,fun _ nx => (script_sign_growth_iff r).mpr ⟨nx,joint⟩,
    script_sign_coverage law,positive_phase r joint,script_sign_heat law,bit,
    (Range.early_iff r _).mpr (script_sign_all_squares r joint)⟩

#print axioms script_sign_unmarked
#print axioms script_sign_split
#print axioms script_sign_entry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
