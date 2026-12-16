import ReturnFrameTower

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

/-- Recording preserves exactly the hypotheses still required for a claim. -/
theorem cf_membership (Q : X → X → Prop) (P : Prop) (n m : Nat) :
    ((∀ e K L, rf_solution Q e K L → fold_record K n (fold_record L m P)) ↔
      (cf_datum Q → P)) ∧
    ((∃ e K L, rf_solution Q e K L ∧ fold_record K n (fold_record L m P)) ↔
      cf_datum Q ∧ P) :=
  ⟨(uc_membership Q P n m).1.trans (imp_congr cf_exact.symm Iff.rfl),
    (uc_membership Q P n m).2.trans (and_congr cf_exact.symm Iff.rfl)⟩

/-- Each face records the input, the actual reference and the rules
that supplied the marks, additive laws, sign and solution equivalence. -/
theorem cf_record (s : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m (
      cf_datum Q ∧ cf_datum (Links K) ∧ cf_datum (Links L) ∧
      (∃ o M, cf_frame Q e o M ∧ SumLaws Q o ∧ po_map Q o) ∧
      (∀ (Y : Type) (R : Y → Y → Prop), cf_datum R ↔
        ∃ E A, rf_solution R E A (cs_face_other A)) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E O : Y),
        (∃ T, cf_frame R E O T) ↔
        (∀ x y, R x y → R y x) ∧ ∃ D T, sc_pair R D D ∧ uc_base (ProbeHit R D) E O T) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E O : Y) (T : Y → Y → Prop),
        cf_frame R E O T → E≠O ∧ Origin R O ∧ co_turns R E O ∧ SumLaws R O ∧
          (uc_base R E O T ∨ (R E E ∧ uc_base (po_flip R O) E O (Chain (po_neg R O) T)))) ∧
      ∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp s))
  apply (fold n _).1.mpr
  apply (fold m _).2.mpr
  have back {R : X → X → Prop} (sol : rf_solution R e K L) : cf_datum R :=
    ⟨(cf_equation.mp sol).1.1,e,(cf_equation.mp sol).1.2⟩
  obtain ⟨k,l,_⟩ := rf_again s
  obtain ⟨a,T,g⟩ := (cf_equation.mp s).1.2
  have seed := (cf_unmarked g).2.2.2
  refine ⟨back s,back k,back l,⟨a,T,g,cf_addition seed,cf_opposite seed⟩,
    fun _ _ => cf_solution,fun _ _ _ _ => cf_marked,?_,fold⟩
  intro Y R E O N h
  obtain ⟨ne,z,turn,b⟩ := cf_unmarked h
  exact ⟨ne,z,turn,cf_addition b,cf_cases h⟩

/-- A single closed witness meets the entire new input, including
the product tests on the original relation, and returns it. -/
theorem cf_inhabited :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      cf_datum Q ∧ rf_solution Q e K L ∧
      (∀ n m, fold_record K n (fold_record L m (cf_datum Q))) ∧
      ∀ H, (∀ x, ∃ y, H x y) → (∀ y, ∃ x, H x y) → (ir_carry H K K ↔ ir_carry H L L) := by
  obtain ⟨X,Q,e,K,L,d,s,_⟩ := uc_inhabited
  have q := cf_exact.mpr d
  exact ⟨X,Q,e,K,L,q,s,fun n m => (cf_membership Q _ n m).1.mpr (fun h => h) e K _ s,
    fun H l r => (tn_one s s l r).1⟩

/-- The broader joint completion test can still fail. -/
theorem cf_missing :
    ∃ (X : Type) (Q : X → X → Prop) (e f o i : X),
      cf_datum Q ∧ rf_law Q e o ∧ Start Q e f o ∧ AxialPhase Q e f o i ∧
      hr_unbounded Q e f ∧ ¬ (hr_hit Q e o ∧ sd_fixed Q e f o) := by
  obtain ⟨X,Q,e,f,o,i,d,h⟩ := uc_missing
  exact ⟨X,Q,e,f,o,i,cf_exact.mpr d,h⟩

/-- Two solutions disagree about an interior comparison at twice the unit. -/
theorem cf_examples :
    ∃ (X Y : Type) (K : X → X → X → Prop) (C : Y → Y → Y → Prop)
      (e f d : X) (E F b : Y),
      cf_datum (Links K) ∧ cf_datum (Links C) ∧
      rf_solution (Links K) e K (cs_face_other K) ∧
      rf_solution (Links C) E C (cs_face_other C) ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧
      ¬ bs_open (Links K) (cs_face_other K) d ∧ bs_open (Links C) (cs_face_other C) b := by
  obtain ⟨X,Y,K,C,e,f,d,E,F,b,p,q,h⟩ := uc_examples
  exact ⟨X,Y,K,C,e,f,d,E,F,b,cf_exact.mpr p,cf_exact.mpr q,h⟩

#print axioms cf_membership
#print axioms cf_record
#print axioms cf_inhabited
#print axioms cf_missing
#print axioms cf_examples
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
