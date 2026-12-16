import ReturnLocalFeedback
import ReturnLocalRead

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

/-- Two applications of the same law give different answers at the
    doubled unit. Neither construction needs the other as a premise. -/
theorem lm_examples :
    ∃ (X Y : Type) (K : X → X → X → Prop) (C : Y → Y → Y → Prop)
      (e f d : X) (E F b : Y),
      lm_datum (Links K) ∧ lm_datum (Links C) ∧
      rf_solution (Links K) e K (cs_face_other K) ∧
      rf_solution (Links C) E C (cs_face_other C) ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧
      ¬ bs_open (Links K) (cs_face_other K) d ∧ bs_open (Links C) (cs_face_other C) b := by
  obtain ⟨X,Y,K,C,e,f,_,d,_,E,F,_,b,p,q,_,_,_,_,_,dd,bb,no,yes,_⟩ := cs_examples
  exact ⟨X,Y,K,C,e,f,d,E,F,b,⟨e,lm_readback p⟩,⟨E,lm_readback q⟩,p,q,dd,bb,no,yes⟩

theorem lm_missing :
    ∃ (X : Type) (Q : X → X → Prop) (e f o i : X),
      lm_datum Q ∧ rf_law Q e o ∧ Start Q e f o ∧ AxialPhase Q e f o i ∧
      hr_unbounded Q e f ∧ ¬ (hr_hit Q e o ∧ sd_fixed Q e f o) := by
  obtain ⟨X,Q,e,f,o,i,d,h⟩ := cs_missing
  exact ⟨X,Q,e,f,o,i,lm_exact.mpr d,h⟩

/-- The final motion condition is independent of the preceding
    chart tests even with expansion and the indicated responses. -/
theorem lm_no_echo :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      lm_anchored (Links K) e o ∧ lm_support (Links K) e ∧ lm_bound (Links K) e ∧
      Expands K K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      ¬ lm_mobile (Links K) e ∧ ¬ lm_echo (Links K) e (Dual (Links K) e true) := by
  obtain ⟨X,K,e,f,o,_,g,b,ex,un,heat,_,_,bad⟩ := pj_real_closed
  obtain ⟨_,st⟩ := pj_start.mp ⟨g,b⟩
  obtain ⟨_,v,s,h⟩ := lm_start_back st
  have no : ¬ lm_mobile (Links K) e := fun t =>
    bad ((lm_mobile_iff st.1.spine (fun _ _ => lm_motion st.1.spine (pj_axis_of st))).mp t)
  exact ⟨X,K,e,f,o,lm_anchor_iff.mpr v,s,h,ex,un,heat,no,
    fun t => no ((lm_feedback v s h).mpr t)⟩

#print axioms lm_examples
#print axioms lm_missing
#print axioms lm_no_echo
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
