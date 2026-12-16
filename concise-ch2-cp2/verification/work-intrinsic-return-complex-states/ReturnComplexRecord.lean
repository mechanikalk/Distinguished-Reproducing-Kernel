import ReturnComplexFrame
import ReturnComplexObject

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

/-- Recoverability and the common scale law can be recorded on
    either face, together with the finite recording rule. -/
theorem cs_record (p : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m (
      (∀ U, (cs_object K U ↔ cs_object L U) ∧
        (cs_object K U ∧ ¬ Pole U ↔ Agree U K) ∧
        (cs_object K U ∧ Pole U ↔ Agree U L)) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E F O : Y), cx_frame K e R E F O →
        ∃ G I, Bridge (Links K) R G ∧ G e E ∧ AxialPhase R E F O I ∧
          (∀ x, ∃ α β, cs_grid R E F I x α β) ∧
          ((∀ α β, cs_state R E F α → cs_state R E F β → ∃ x, cs_grid R E F I x α β) ↔ rv_closed K) ∧
          ((∀ U, mc_state R E F U → sd_eq (mc_sum R E F U (mc_point R E F E)) U → False) →
            ∀ x y d u v w α β γ δ ζ, G x u → G y v → G d w →
              cs_grid R E F I u α β → cs_grid R E F I v γ δ → cs_eval R E F I w ζ →
              (K x y d ↔ cs_step R E F O (cs_pair R E F O α β γ δ) (cs_one R E F O) ζ) ∧
              (UnitInterior R u → UnitInterior R v →
                (L x y d ↔ cs_step R E F O (cs_neg R E F O (cs_pair R E F O α β γ δ)) ζ
                  (cs_one R E F O))))) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp p))
  apply (fold n _).1.mpr
  apply (fold m _).2.mpr
  refine ⟨fun U => ?_,?_,fold⟩
  · obtain ⟨a,b,c,_⟩ := cs_object_read p U
    exact ⟨a,b,c⟩
  intro Y R E F O u
  obtain ⟨G,I,g,ee,ph,all,onto,read⟩ := cs_frame_read p u
  refine ⟨G,I,g,ee,ph,all,onto,?_⟩
  intro no x y d a b c α β γ δ ζ xa yb dc av bv cv
  obtain ⟨k,l⟩ := read ((sd_no_freeze_iff u.2.1).mpr no) x y d a b c α β γ δ ζ xa yb dc av bv cv
  exact ⟨k,fun ix iy => ((cs_face_independent p).1 x y d).symm.trans (l ix iy)⟩

#print axioms cs_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
