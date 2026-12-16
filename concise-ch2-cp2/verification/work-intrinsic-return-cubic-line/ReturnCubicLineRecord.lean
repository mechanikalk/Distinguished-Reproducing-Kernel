import ReturnCubicLineRange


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

variable {S : Nat → X → Prop}

/-- Testing the coverage of compact values is strictly stronger than
    testing whether every generated scalar joins the history. -/
theorem cu_missing_value :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧
      (∀ x, ∃ m, ∀ n, m ≤ n → S n x) ∧
      ¬ (∀ d, cb_constructible (Links K) e f o d → cu_read K S d) := by
  obtain ⟨X,K,L,e,f,o,S,j,miss⟩ := cu_without
  obtain ⟨d,_,cd,_,v⟩ := cu_double j
  refine ⟨_,_,_,_,_,_,_,j,?_,fun all => miss (v.mp (all d cd))⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cover,_⟩ := j
  intro x
  obtain ⟨m,k⟩ := cover _ (Release.single x)
  exact ⟨m,fun n le => k n le x rfl⟩

/-- Both histories have the same established thermal, growth and unit
    properties. They disagree on the finite observation at the doubled
    unit. Neither table, nor even the fixed additive incidence lines,
    can be matched. -/
theorem cu_joint :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o d : X) (E F O t : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop),
      cu_history K L e f o S ∧ cu_history C D E F O A ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E t ∧
      (∃ m, ∀ n, m ≤ n → S n d) ∧ (∃ m, ∀ n, m ≤ n → A n t) ∧
      (¬ cu_read K S d) ∧ cu_read C A t ∧
      (¬ ∃ T, cx_line (Links K) e f (Links C) E F T) ∧
      (∀ G : X → Y → Prop, (∀ x, ∃ y, G x y) → (∀ y, ∃ x, G x y) →
        (¬ ir_carry G K C) ∧ (¬ ir_carry G L D)) := by
  obtain ⟨X,K,L,e,f,o,S,h,miss⟩ := cu_without
  obtain ⟨Y,C,D,E,F,O,A,j,hit⟩ := cu_with
  obtain ⟨d,dd,_,c,rd⟩ := cu_double h
  obtain ⟨t,tt,_,v,rt⟩ := cu_double j
  have u : cx_frame K e (Links K) e f o := ⟨h.2.1,h.2.2.1,Eq,bridge_identity _,rfl⟩
  have w : cx_frame C E (Links C) E F O := ⟨j.2.1,j.2.2.1,Eq,bridge_identity _,rfl⟩
  have a := h.2.2.2.1
  have b := j.2.2.2.1
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,j,dd,tt,c,v,fun k => miss (rd.mp k),
    rt.mpr hit,?_,fun _ => cb_separate a b miss hit⟩
  intro m
  obtain ⟨_,left,right,k,_⟩ := (cx_selection a b u w).mp m
  exact (cb_separate a b miss hit left right).1 k

/-- Each accepted pair records its history tests, the range equivalence,
    the failure of universal selection and the recording rules themselves
    at arbitrary finite depths. -/
theorem cu_record (j : cu_history K L e f o S) (n m : Nat) :
    fold_record K n (fold_record L m
      (cu_history K L e f o S ∧
       (∀ d, cu_read K S d ↔ ∃ x y, Times (Links K) e f x x y ∧ Times (Links K) e f y x d) ∧
       (¬ (∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop)
         (e : X) (a : Y) K L C D, rf_solution Q e K L → rf_solution R a C D →
         ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
           ir_carry G K C ∧ ir_carry G L D)) ∧
       (∀ k P, (fold_record K k P ↔ P) ∧ (fold_record L k P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp j.2.2.2.1))
  exact (fold n _).1.mpr ((fold m _).2.mpr
    ⟨j,cu_image j,cu_no_single_orbit,fold⟩)

#print axioms cu_missing_value
#print axioms cu_joint
#print axioms cu_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
