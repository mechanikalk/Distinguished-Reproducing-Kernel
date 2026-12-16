import ReturnExposureLaw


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

/-- Either polarity may supply the relation on names. The computation
    on the chosen rows is entirely by simultaneous pair tests. -/
def ev_solution (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  DistinctAxis Q e ∧
  ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E O : Y),
    (Bridge Q R G ∨ Bridge Q (po_other R) G) ∧ G e E ∧ ev_law R E O ∧
    ir_carry G K (ev_kernel R E) ∧ ir_carry G L (sh_table (ev_kernel R E))

theorem ev_solution_iff : ev_solution Q e K L ↔ po_observe Q e K L := by
  constructor
  · rintro ⟨p,Y,R,G,E,O,b,d,h,u,v⟩
    obtain ⟨T,k⟩ := pj_solution.mp (ev_law_iff.mp h)
    have a := (ev_accepted k).2
    exact ⟨p,Y,R,G,E,O,T,b,d,k,fun x y z => (u x y z).trans (a _ _ _),
      fun x y z => (v x y z).trans (sh_congr a _ _ _)⟩
  rintro ⟨p,Y,R,G,E,O,T,b,d,k,u,v⟩
  obtain ⟨h,a⟩ := ev_accepted k
  exact ⟨p,Y,R,G,E,O,b,d,h,fun x y z => (u x y z).trans (a _ _ _).symm,
    fun x y z => (v x y z).trans (sh_congr a _ _ _).symm⟩

theorem ev_exist : pj_datum Q ↔ ∃ e K L, ev_solution Q e K L := by
  apply pj_exist.trans
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ev_solution_iff.symm

theorem ev_selection (q : pj_datum Q) :
    ev_solution Q e K L ↔ DistinctAxis Q e ∧ po_unit_row Q e ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) :=
  ev_solution_iff.trans (pj_selection q)

theorem ev_again (h : ev_solution Q e K L) :
    ev_solution (Links K) e K L ∧ ev_solution (Links L) e K L ∧
    (∀ x z, ReadS K x x z ↔ z=e) ∧ (∀ x z, ReadS L x x z ↔ z=e) ∧
    Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) := by
  obtain ⟨_,_,_,k,l,rest⟩ := pj_again (ev_solution_iff.mp h)
  exact ⟨ev_solution_iff.mpr k,ev_solution_iff.mpr l,rest⟩

theorem ev_record (h : ev_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (ev_solution Q e K L ∧ ev_solution (Links K) e K L ∧ ev_solution (Links L) e K L ∧
       Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (i j : Y), ev_law R i j ↔ pj_law R i j) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (i j : Y), ev_input R i j →
         Agree (ev_kernel R i) (Dual R i true) ∧ (ev_column_test R i ↔ ev_shared R)) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have r := ev_solution_iff.mp h
  obtain ⟨a,b,_⟩ := ev_again h
  obtain ⟨_,_,pos,neg⟩ := (ev_selection (ev_exist.mpr ⟨_,_,_,h⟩)).mp h
  exact (po_fold r n _).1.mpr ((po_fold r m _).2.mpr
    ⟨h,a,b,pos,neg,fun _ _ _ _ => ev_law_iff,
      fun _ _ _ _ v => ⟨ev_formula v,ev_column_iff v⟩,po_fold r⟩)

#print axioms ev_solution
#print axioms ev_solution_iff
#print axioms ev_exist
#print axioms ev_selection
#print axioms ev_again
#print axioms ev_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
