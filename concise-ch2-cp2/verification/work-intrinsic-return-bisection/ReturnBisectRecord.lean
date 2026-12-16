import ReturnBisectClass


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

/-- Even after forgetting the marks and allowing the opposite input,
    the two concrete solutions cannot be matched. Both fail the new
    condition, although one reads the doubled unit. -/
theorem dy_counter :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o : X) (E F O : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop),
      cu_history K L e f o S ∧ cu_history C D E F O A ∧
      ¬ cb_target K e ∧ cb_target C E ∧
      ¬ dy_incidence (Links K) ∧ ¬ dy_incidence (Links C) ∧
      ¬ ∃ G, Bridge (Links K) (Links C) G ∨ Bridge (Links K) (po_other (Links C)) G := by
  obtain ⟨X,Y,K,L,C,D,e,f,o,E,F,O,S,A,h,j,miss,hit,_,_,no,no'⟩ := lim_two
  have p := h.2.2.2.1
  have q := j.2.2.2.1
  refine ⟨X,Y,K,L,C,D,e,f,o,E,F,O,S,A,h,j,miss,hit,
    fun t => no ((lim_split p).mp ((dy_reduction p).mp t)).1,
    fun t => no' ((lim_split q).mp ((dy_reduction q).mp t)).1,?_⟩
  intro bridge
  obtain ⟨G,l,r,k⟩ := (po_class (ev_solution_iff.mp (rf_solution_iff.mp p))
    (ev_solution_iff.mp (rf_solution_iff.mp q))).1.mp bridge
  exact (cb_separate p q miss hit l r).1 k

/-- Both signed tables can record the conditional selection result,
    including how the unmarked condition compares with the actual
    columns, the two formulas and the finite recording rules. -/
theorem dy_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       (dy_incidence Q ↔ dy_intrinsic K) ∧
       (dy_incidence Q ↔ lim_joint K L e) ∧
       (dy_incidence Q → lim_wlpo ∧ cb_target K e) ∧
       (∀ (Y : Type) (R : Y → Y → Prop), pj_datum R → dy_incidence Q →
         (dy_incidence R ↔ ∃ G, Bridge Q R G ∨ Bridge Q (po_other R) G)) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  have q := rf_exist.mpr ⟨e,K,L,h⟩
  obtain ⟨_,_,a,b⟩ := (rf_selection q).mp h
  exact (fold n _).1.mpr ((fold m _).2.mpr ⟨a,b,(dy_on h).symm,
    (dy_on h).symm.trans (dy_joint h),dy_necessary h,fun _ _ j => dy_class q j,fold⟩)

#print axioms dy_counter
#print axioms dy_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
