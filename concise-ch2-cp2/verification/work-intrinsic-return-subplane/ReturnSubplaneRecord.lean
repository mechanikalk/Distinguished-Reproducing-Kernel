import ReturnSubplaneStrict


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

/-- Exhaustion of the full plane by construction, even with both
    evaluations available, is equivalent to generation of the fixed line. -/
theorem gp_coverage (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U, gp_closed Q e f o U → gp_outputs Q e U → ∀ x, U x) ↔
      ge_exhaustive Q e f o := by
  constructor
  · intro cover x fx
    obtain ⟨U,u,v,_,w⟩ := gp_stable h s
    exact (w x fx).mp (cover U u v x)
  intro gen U u _ x
  obtain ⟨i,ph⟩ := cx_phase h s
  have p := s.1.spine
  have scalar {z : X} (r : Radial Q e z) : gp_complex Q e f o i z := by
    obtain ⟨a,b,w⟩ := cartesian_exists p (cx_ab s) ph r
    exact ⟨a,b,w,gen a w.realPart,gen b w.imagPart⟩
  obtain ⟨a,b,g⟩ := p.cover x
  exact gp_least s ph u ⟨a,b,g,scalar g.1,scalar g.2.1⟩

/-- One common reference. The test for coverage uses only geometric
    operations and outputs on the target frame. -/
theorem gp_selection :
    ∃ (X : Type) (Q : X → X → Prop) (e : X),
      rf_solution Q e (Dual Q e true) (Dual Q e false) ∧
      ∀ (Y : Type) (R : Y → Y → Prop) (E : Y) C D, rf_solution R E C D →
        ∃ T, gp_copy Q e C D E T ∧
          ∀ (Z : Type) (P : Z → Z → Prop) (i j u : Z), cx_frame C E P i j u →
            ((∀ y, ∃ x, T x y) ↔
             ∀ V, gp_closed P i j u V → gp_outputs P i V → ∀ y, V y) := by
  obtain ⟨X,Q,e,_,_,_,_,_,r,_,all⟩ := gp_universal
  refine ⟨X,Q,e,r,?_⟩
  intro Y R E C D k
  obtain ⟨T,b,u⟩ := all Y R E C D k
  exact ⟨T,b,fun _ _ _ _ _ v => (u _ _ _ _ _ v).trans (gp_coverage v.1 v.2.1).symm⟩

/-- Both tables record the common copy, closure test, and finite
    recording rule itself. Only an actual solution is needed here. -/
theorem gp_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      ((∃ (Z : Type) (P : Z → Z → Prop) (i : Z),
         rf_solution P i (Dual P i true) (Dual P i false) ∧ ∃ T, gp_copy P i K L e T) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (E F O : Y), cx_frame K e R E F O →
         ∀ x, (∀ U, gp_closed R E F O U → U x) ↔
               (∀ U, gp_closed R E F O U → gp_outputs R E U → U x)) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  obtain ⟨Z,P,i,r,all⟩ := gp_selection
  obtain ⟨T,v,_⟩ := all X Q e K L h
  exact (fold n _).1.mpr ((fold m _).2.mpr
    ⟨⟨Z,P,i,r,T,v⟩,fun _ _ _ _ _ u => gp_feedback u.1 u.2.1,fold⟩)

#print axioms gp_coverage
#print axioms gp_selection
#print axioms gp_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
