import ReturnGeneratedTables
import ReturnGeneratedClassification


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


open Concise.FieldModel
variable {G H : Type} [Base G] [Base H]
variable {P : G → X → Prop} {a₁ a₂ a₃ : G}
variable {C D' : Y → Y → Y → Prop} {S : Nat → X → Prop} {A' : Nat → Y → Prop}

/-- The same two histories agree on both signed restrictions while
    disagreeing on attainment of the doubled unit in the full tables. -/
theorem ge_boundary :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o d : X) (E F O t : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop) (T : X → Y → Prop),
      cu_history K L e f o S ∧ cu_history C D E F O A ∧
      ge_match (Links K) e f o (Links C) E F O T ∧ ir_carry T K C ∧ ir_carry T L D ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E t ∧ T d t ∧
      (¬ cu_read K S d) ∧ cu_read C A t ∧
      (∀ G : X → Y → Prop, (∀ x, ∃ y, G x y) → (∀ y, ∃ x, G x y) →
        (¬ ir_carry G K C) ∧ (¬ ir_carry G L D)) := by
  obtain ⟨X,Y,K,L,C,D,e,f,o,d,E,F,O,t,S,A,h,k,u,v,_,_,miss,hit,_,no⟩ := cu_joint
  obtain ⟨T,m,_,mc,md,_⟩ := ge_tables h.2.1 h.2.2.1 h.2.2.2.2.1 k.2.1 k.2.2.1 k.2.2.2.2.1
  have ee := (ge_match_unit h.2.2.1 k.2.2.1 m).1
  obtain ⟨z,l⟩ := m.2.1 d (cb_add cb_one cb_one u)
  have p := k.2.2.1.1.spine
  have eq := p.incidence.single p.moves ((m.2.2.2.1 ee ee l).mp u) v
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,T,h,k,m,mc,md,u,v,eq ▸ l,miss,hit,no⟩

/-- Fold the agreement, its precise uniqueness and the failed universal
    statement back into the returned tables at any two finite depths. -/
theorem ge_record (h : cu_history K L e f o S) (k : cu_history C D' E F O A') (n m : Nat) :
    fold_record K n (fold_record L m
      ((∃ T, ge_match (Links K) e f o (Links C) E F O T ∧
          (∀ W, ge_match (Links K) e f o (Links C) E F O W → ∀ x y, T x y ↔ W x y) ∧
          ir_carry T K C ∧ ir_carry T L D') ∧
       (¬ ∀ (Z : Type) (P : Z → Z → Prop) (a b c : Z),
          rf_law P a c → Start P a b c → ge_exhaustive P a b c) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h.2.2.2.1))
  obtain ⟨T,t,u,v,w,_⟩ := ge_tables h.2.1 h.2.2.1 h.2.2.2.2.1 k.2.1 k.2.2.1 k.2.2.2.2.1
  exact (fold n _).1.mpr ((fold m _).2.mpr ⟨⟨T,t,u,v,w⟩,ge_failure,fold⟩)

#print axioms ge_boundary
#print axioms ge_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
