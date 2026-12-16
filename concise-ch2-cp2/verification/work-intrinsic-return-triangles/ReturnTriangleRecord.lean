import ReturnTriangleBridge
import ReturnTriangleQuad
import ReturnTriangleRecover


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
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- No field, candidate response, or witness frame is supplied.
    The marked relation fixes the two formulas, and the measurements
    can be taken on the original names using the recovered incidence. -/
theorem tg_selection (h : rf_solution Q e K L) :
    Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
    ∃ o, Origin (Links K) o ∧ tg_readout (Links K) e o K L := by
  obtain ⟨_,_,a,b⟩ := (rf_selection (rf_exist.mpr ⟨e,K,L,h⟩)).mp h
  obtain ⟨Y,R,E,F,O,w⟩ := cx_source h
  obtain ⟨_,g,_,k,l,_,m⟩ := gp_frame h w
  obtain ⟨o,t⟩ := g.right O
  have r := tg_law_readout w.1 ((rf_seen (rf_forward w.1).1).mpr
    (show Agree (Dual R E true) (Dual R E true) ∧ Agree (Dual R E false) (Dual R E false)
      from ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩))
  refine ⟨a,b,o,?_,tg_bridge g t k l (fun i => (m i).2) r⟩
  intro x j
  obtain ⟨_,u⟩ := g.left x
  exact w.2.1.1.spine.origin _ ((g.edge t u).mp j)

/-- Two solutions with the selected formulas and the joint recovery
    property disagree on a compact reading of the doubled unit. -/
theorem tg_distinct :
    ∃ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop) (e o : X) (E O : Y)
      (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop),
      rf_solution Q e K L ∧ rf_solution R E C D ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
      Agree C (Dual R E true) ∧ Agree D (Dual R E false) ∧
      Origin (Links K) o ∧ tg_readout (Links K) e o K L ∧
      Origin (Links C) O ∧ tg_readout (Links C) E O C D ∧
      ¬ cb_target K e ∧ cb_target C E ∧
      ∀ G : X → Y → Prop, (∀ x, ∃ y, G x y) → (∀ y, ∃ x, G x y) →
        (¬ ir_carry G K C) ∧ (¬ ir_carry G L D) := by
  obtain ⟨X,Y,Q,R,e,E,K,L,C,D,h,j,n,y,g⟩ := cu_examples
  obtain ⟨a,b,o,t,u⟩ := tg_selection h
  obtain ⟨c,d,O,v,w⟩ := tg_selection j
  exact ⟨X,Y,Q,R,e,o,E,O,K,L,C,D,h,j,a,b,c,d,t,u,v,w,n,y,g⟩

theorem tg_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       (∃ o, Origin (Links K) o ∧ tg_readout (Links K) e o K L) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  obtain ⟨a,b,c⟩ := tg_selection h
  exact (fold n _).1.mpr ((fold m _).2.mpr ⟨a,b,c,fold⟩)

#print axioms tg_selection
#print axioms tg_distinct
#print axioms tg_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
