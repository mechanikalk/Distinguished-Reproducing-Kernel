import ReturnMeetFreeze
import ReturnCoExamples

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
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
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

theorem mt_missing :
    ∃ (X : Type) (Q : X → X → Prop) (e f o i : X),
      mt_datum Q ∧ rf_law Q e o ∧ Start Q e f o ∧ AxialPhase Q e f o i ∧
      hr_unbounded Q e f ∧ ¬ (hr_hit Q e o ∧ sd_fixed Q e f o) := by
  obtain ⟨X,Q,e,f,o,i,d,h⟩ := lm_missing
  exact ⟨X,Q,e,f,o,i,(mt_exact.trans (co_exact.trans er_exact)).mpr d,h⟩

theorem mt_examples :
    ∃ (X Y : Type) (K : X → X → X → Prop) (C : Y → Y → Y → Prop)
      (e f d : X) (E F b : Y),
      mt_datum (Links K) ∧ mt_datum (Links C) ∧
      rf_solution (Links K) e K (cs_face_other K) ∧
      rf_solution (Links C) E C (cs_face_other C) ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧
      ¬ bs_open (Links K) (cs_face_other K) d ∧ bs_open (Links C) (cs_face_other C) b := by
  obtain ⟨X,Y,K,C,e,f,d,E,F,b,p,q,h⟩ := lm_examples
  exact ⟨X,Y,K,C,e,f,d,E,F,b,(mt_exact.trans (co_exact.trans er_exact)).mpr p,(mt_exact.trans (co_exact.trans er_exact)).mpr q,h⟩


/-- A closed counterexample to testing the displacement only at its
two marks. The relation itself has a successful calibration. -/
theorem mt_frozen :
    ∃ (X : Type) (P : X → X → Prop) (e a o : X) (M N : X → X → Prop),
      mt_process P e o M ∧ Radial P e a ∧ a≠e ∧
      ex_shift P a o N ∧ ¬ N a a ∧ co_turns P a o ∧
      (∀ D, sc_pair P D D → co_trials P a o D) ∧
      (∀ n, ∃ z, gr_past P N o (n+1) z ∧ ¬ gr_past P N o n z) ∧
      (∃ x, Radial P a x ∧ N x x ∧ ∀ n y, gr_path N x n y → SameRow P x y) ∧
      ¬ ∃ i T, mt_process P a i T := by
  obtain ⟨X,Q,_,_,_,_,⟨_,e,o,D,M,_,p⟩,_⟩ := mt_missing
  obtain ⟨a,N,ra,ne,_,rest⟩ := mt_freeze p
  exact ⟨X,ProbeHit Q D,e,a,o,M,N,p,ra,ne,rest⟩

#print axioms mt_missing
#print axioms mt_examples
#print axioms mt_frozen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
