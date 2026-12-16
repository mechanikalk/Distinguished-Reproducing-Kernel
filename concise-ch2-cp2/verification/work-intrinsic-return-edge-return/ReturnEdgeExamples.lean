import ReturnEdgeChart
import ReturnEdgeFreeze
import ReturnLocalExamples

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- Old comparison preservation and even the fresh positive
    comparison test do not by themselves force the contact rule. -/
theorem er_no_match :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (M : X → X → Prop),
      (∀ x y, Links K x y → Links K y x) ∧ ex_shift (Links K) e o M ∧
      (∀ x, ∃ y D, sc_turn (Links K) D ∧ D o o ∧ D x y ∧ Aligned (Links K) e y) ∧
      er_fresh (Links K) e M ∧ Expands K K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧ ¬ er_answers (Links K) e o := by
  obtain ⟨X,K,e,f,o,_,g,b,ex,un,heat,_,_,bad⟩ := pj_real_closed
  obtain ⟨_,st⟩ := pj_start.mp ⟨g,b⟩
  obtain ⟨_,v,_,_⟩ := lm_start_back st
  obtain ⟨M,c⟩ := tr_chart_of st
  refine ⟨X,K,e,f,o,M,v.1,ex_shift_of c.2.2.2.1,(lm_anchor_iff.mpr v).2.2.1,
    er_chart_fresh st c,ex,un,heat,?_⟩
  intro a
  exact bad ((lm_mobile_iff st.1.spine (fun _ _ => lm_motion st.1.spine (pj_axis_of st))).mp
    (er_law v a).2.2.2)

theorem er_missing :
    ∃ (X : Type) (Q : X → X → Prop) (e f o i : X),
      er_datum Q ∧ rf_law Q e o ∧ Start Q e f o ∧ AxialPhase Q e f o i ∧
      hr_unbounded Q e f ∧ ¬ (hr_hit Q e o ∧ sd_fixed Q e f o) := by
  obtain ⟨X,Q,e,f,o,i,d,h⟩ := lm_missing
  exact ⟨X,Q,e,f,o,i,er_exact.mpr d,h⟩

theorem er_examples :
    ∃ (X Y : Type) (K : X → X → X → Prop) (C : Y → Y → Y → Prop)
      (e f d : X) (E F b : Y),
      er_datum (Links K) ∧ er_datum (Links C) ∧
      rf_solution (Links K) e K (cs_face_other K) ∧
      rf_solution (Links C) E C (cs_face_other C) ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧
      ¬ bs_open (Links K) (cs_face_other K) d ∧ bs_open (Links C) (cs_face_other C) b := by
  obtain ⟨X,Y,K,C,e,f,d,E,F,b,p,q,h⟩ := lm_examples
  exact ⟨X,Y,K,C,e,f,d,E,F,b,er_exact.mpr p,er_exact.mpr q,h⟩

#print axioms er_no_match
#print axioms er_missing
#print axioms er_examples
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
