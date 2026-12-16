import ReturnUnitActions
import ReturnUnitTower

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

variable {L : X → X → X → Prop}

/-- The new input returns on both links, and both tables record
the input, exact symmetry criterion, and the reduction itself. -/
theorem uc_record (s : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m (
      uc_datum Q ∧ uc_datum (Links K) ∧ uc_datum (Links L) ∧
      (∀ H, (Bridge Q Q H ↔ Bridge (Links K) (Links K) H) ∧
        (Bridge Q Q H ↔ Bridge (Links L) (Links L) H)) ∧
      (∀ H, (∀ x, ∃ y, H x y) → (∀ y, ∃ x, H x y) →
        (ir_carry H K K ↔ Bridge Q Q H ∧ H e e) ∧
        (ir_carry H L L ↔ Bridge Q Q H ∧ H e e)) ∧
      (∀ (Y : Type) (R : Y → Y → Prop), uc_datum R ↔
        ∃ E A, rf_solution R E A (cs_face_other A)) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E O : Y) (T : Y → Y → Prop),
        uc_process R E O T ↔ mt_process R E O T) ∧
      ∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp s))
  apply (fold n _).1.mpr
  apply (fold m _).2.mpr
  have back {R : X → X → Prop} (sol : rf_solution R e K L) : uc_datum R := by
    obtain ⟨o,D,M,sy,d,p⟩ := (mt_equation.mp sol).1
    exact uc_exact.mpr ⟨sy,e,o,D,M,d,p⟩
  obtain ⟨k,l,_⟩ := rf_again s
  exact ⟨back s,back k,back l,fun _ => uc_bridges s,fun _ => uc_exact_action s,
    fun _ _ => uc_solution,fun _ _ _ _ _ => uc_equivalent,fold⟩

/-- A single closed witness meets the entire new input, including
the product tests on the original relation, and returns it. -/
theorem uc_inhabited :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      uc_datum Q ∧ rf_solution Q e K L ∧
      (∀ n m, fold_record K n (fold_record L m (uc_datum Q))) ∧
      ∀ H, (∀ x, ∃ y, H x y) → (∀ y, ∃ x, H x y) → (ir_carry H K K ↔ ir_carry H L L) := by
  obtain ⟨X,Q,e,K,L,d,s,_⟩ := scp_inhabited
  have q := uc_exact.mpr d
  exact ⟨X,Q,e,K,L,q,s,fun n m => (uc_membership Q _ n m).1.mpr (fun h => h) e K _ s,
    fun H l r => (tn_one s s l r).1⟩

/-- The broader joint completion test can still fail. -/
theorem uc_missing :
    ∃ (X : Type) (Q : X → X → Prop) (e f o i : X),
      uc_datum Q ∧ rf_law Q e o ∧ Start Q e f o ∧ AxialPhase Q e f o i ∧
      hr_unbounded Q e f ∧ ¬ (hr_hit Q e o ∧ sd_fixed Q e f o) := by
  obtain ⟨X,Q,e,f,o,i,d,h⟩ := mt_missing
  exact ⟨X,Q,e,f,o,i,uc_exact.mpr d,h⟩

/-- Two solutions disagree about an interior comparison at twice the unit. -/
theorem uc_examples :
    ∃ (X Y : Type) (K : X → X → X → Prop) (C : Y → Y → Y → Prop)
      (e f d : X) (E F b : Y),
      uc_datum (Links K) ∧ uc_datum (Links C) ∧
      rf_solution (Links K) e K (cs_face_other K) ∧
      rf_solution (Links C) E C (cs_face_other C) ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧
      ¬ bs_open (Links K) (cs_face_other K) d ∧ bs_open (Links C) (cs_face_other C) b := by
  obtain ⟨X,Y,K,C,e,f,d,E,F,b,p,q,h⟩ := mt_examples
  exact ⟨X,Y,K,C,e,f,d,E,F,b,uc_exact.mpr p,uc_exact.mpr q,h⟩

#print axioms uc_record
#print axioms uc_inhabited
#print axioms uc_missing
#print axioms uc_examples
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
