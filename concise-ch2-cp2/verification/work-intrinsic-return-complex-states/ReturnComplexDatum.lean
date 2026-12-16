import ReturnComplexRecord
import ReturnComplexExample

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

/-- The need for an unbounded unit scale at the completion step
    can be read off from additive inverses alone. -/
theorem cs_neg_test (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ α, cs_state Q e f α → cs_eq (cs_add Q e f α (cs_neg Q e f o α)) (cs_zero Q e f o)) ↔ hr_unbounded Q e f := by
  refine ⟨fun inv => (sd_inv_iff h s).mpr ?_,fun nh _ => cs_add_neg h s nh⟩
  intro U u
  exact (inv _ (cs_real_state s u)).1

/-- A single starting premise. Neither a solution nor a start frame
    is an input. The last two clauses locate exactly where the
    completion can require more than the original point geometry. -/
theorem cs_datum (q : pj_datum Q) :
    ∃ e K, rf_solution Q e K (cs_face_other K) ∧
      (∀ U, cs_object K U ↔ cs_object (cs_face_other K) U) ∧
      (∀ x y, UnitInterior (Links K) x → UnitInterior (Links K) y →
        ∃ b, cs_face_neg (Links K) y b ∧ UnitInterior (Links K) b ∧
          ∀ z, cs_face_other K x y z ↔
            ∃ a, K x b a ∧ Projective.inverse (Links K) e a z) ∧
      ∃ (Y : Type) (R : Y → Y → Prop) (E F O I : Y),
        cx_frame K e R E F O ∧ AxialPhase R E F O I ∧
        (∀ x, ∃ α β, cs_grid R E F I x α β) ∧
        ((∀ α, cs_state R E F α →
          cs_eq (cs_add R E F α (cs_neg R E F O α)) (cs_zero R E F O)) ↔
          ∀ U, mc_state R E F U → ¬ sd_eq (mc_sum R E F U (mc_point R E F E)) U) ∧
        ((∀ α β, cs_state R E F α → cs_state R E F β → ∃ x, cs_grid R E F I x α β) ↔
          hr_hit R E O ∧ sd_fixed R E F O) := by
  obtain ⟨e,K,p⟩ := cs_face_single.1.mp q
  obtain ⟨Y,R,E,F,O,m⟩ := cx_source p
  obtain ⟨I,ph⟩ := cx_phase m.1 m.2.1
  refine ⟨e,K,p,fun U => (cs_object_read p U).1,?_,Y,R,E,F,O,I,m,ph,
    cs_grid_total m.2.1 ph,(cs_neg_test m.1 m.2.1).trans (sd_no_freeze_iff m.2.1),
    (cs_grid_onto m.2.1).trans (cs_eval_joint m.1 m.2.1 ph)⟩
  intro x y ix iy
  obtain ⟨b,yb,ib,v,_⟩ := cs_face_ball p ix iy
  exact ⟨b,yb,ib,v⟩

/-- The formal datum, even with no frozen state in this frame,
    does not guarantee that the original plane is complete. -/
theorem cs_missing :
    ∃ (X : Type) (Q : X → X → Prop) (e f o i : X),
      pj_datum Q ∧ rf_law Q e o ∧ Start Q e f o ∧ AxialPhase Q e f o i ∧
      hr_unbounded Q e f ∧ ¬ (hr_hit Q e o ∧ sd_fixed Q e f o) := by
  obtain ⟨X,_,K,_,e,f,o,_,i,_,_,_,_,p,_,s,h,ph,nh,gap,_⟩ := cs_examples
  exact ⟨X,Links K,e,f,o,i,rf_exist.mpr ⟨e,_,_,p⟩,h,s,ph,nh,
    fun full => gap ((cs_grid_onto s).mpr ((cs_eval_joint h s ph).mpr full))⟩

#print axioms cs_neg_test
#print axioms cs_datum
#print axioms cs_missing
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
