import ReturnScalarConjugation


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

/-- Record the existence and comparison of presentations without choosing
    canonical names for equivalent rows. -/
theorem cx_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (rf_solution Q e K L ∧
       (∃ (Z : Type) (P : Z → Z → Prop) (a b c : Z), cx_frame K e P a b c) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (E : Y) C D, rf_solution R E C D →
        ∀ (Z Z' : Type) (P : Z → Z → Prop) (P' : Z' → Z' → Prop)
          (a b c : Z) (u v w : Z'), cx_frame K e P a b c → cx_frame C E P' u v w →
         ((∃ T, cx_line P a b P' u v T) ↔
           ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
             ir_carry G K C ∧ ir_carry G L D)) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have r := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  exact (r n _).1.mpr ((r m _).2.mpr
    ⟨h,cx_source h,fun _ _ _ _ _ j _ _ _ _ _ _ _ _ _ _ => cx_selection h j,r⟩)

/-- A single constructed growing table admits a nontrivial involution
    on rows that fixes the real scalars and carries both kernels. -/
theorem cx_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o i j : X) (G : X → X → Prop)
      (S : Nat → X → Prop),
      rf_law (Links K) e o ∧ Start (Links K) e f o ∧ rf_solution (Links K) e K L ∧
      AxialPhase (Links K) e f o i ∧ i≠j ∧ Plus (Links K) e f i j o ∧
      Bridge (Links K) (Links K) G ∧ G e e ∧ G i j ∧ ¬ G i i ∧
      (∀ x y z, G x y → G y z → SameRow (Links K) x z) ∧
      (∀ x y, Radial (Links K) e x → (G x y ↔ Adjoint (Links K) e f x y)) ∧
      ir_carry G K K ∧ ir_carry G L L ∧
      (∀ U : X → Prop, Batch U → ∃ m, ∀ n, m ≤ n → ∀ x, U x → S n x) ∧
      (∀ n, Batch (S n) ∧ cl_larger K (S n) (S (n+1))) := by
  obtain ⟨X,K,L,e,o,S,g,_,h,_,_,cover,steps⟩ := rf_closed
  obtain ⟨f,s⟩ := ev_forward (rf_forward g).1
  obtain ⟨i,ph⟩ := cx_phase g s
  obtain ⟨j,G,ne,sum,d,ee,ij,_,inv,test,k,l⟩ := cx_symmetry h s ph
  have ri := (cx_live s.1.spine ph).1
  exact ⟨X,K,L,e,f,o,i,j,G,S,g,s,h,ph,ne,sum,d,ee,ij,
    fun ii => ne (s.1.axis ri (d.same_row ij ii)).symm,inv,test,k,l,cover,steps⟩

#print axioms cx_record
#print axioms cx_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
