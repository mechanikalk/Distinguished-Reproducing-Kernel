import ReturnProjectivityLaw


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

/-- Pass to a row presentation in either polarity. This is a test
    of binary relations alone. No output, auxiliary frame or power
    is named anywhere in the test. -/
def pj_datum (Q : X → X → Prop) :=
  ∃ e, DistinctAxis Q e ∧
  ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E O : Y),
    (Bridge Q R G ∨ Bridge Q (po_other R) G) ∧ G e E ∧ pj_law R E O

theorem pj_exist : pj_datum Q ↔ ∃ e K L, po_observe Q e K L := by
  apply Iff.trans _ po_equivalence
  constructor
  · rintro ⟨e,p,Y,R,G,E,O,d,de,h⟩
    obtain ⟨_,_,g⟩ := pj_return.mp h
    exact po_start g d de p
  intro q
  obtain ⟨e,_,_,p,Y,R,G,E,O,_,b,de,h,_⟩ := po_equivalence.mp q
  exact ⟨e,p,Y,R,G,E,O,b,de,pj_solution.mpr ⟨_,h⟩⟩

theorem pj_equiv : pj_datum Q ↔ fj_datum Q :=
  pj_exist.trans fj_exist.symm

theorem pj_selection (q : pj_datum Q) :
    po_observe Q e K L ↔ DistinctAxis Q e ∧ po_unit_row Q e ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) :=
  po_formula (po_equivalence.mpr (pj_exist.mp q))

theorem pj_again (h : po_observe Q e K L) :
    pj_datum Q ∧ pj_datum (Links K) ∧ pj_datum (Links L) ∧
    po_observe (Links K) e K L ∧ po_observe (Links L) e K L ∧
    (∀ x z, ReadS K x x z ↔ z=e) ∧ (∀ x z, ReadS L x x z ↔ z=e) ∧
    Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) := by
  obtain ⟨q,_,_,rest⟩ := fj_again (fj_run_iff.mpr h)
  obtain ⟨k,l⟩ := po_repeat h
  exact ⟨pj_equiv.mpr q,pj_exist.mpr ⟨_,_,_,k⟩,pj_exist.mpr ⟨_,_,_,l⟩,k,l,rest⟩

theorem pj_record (h : po_observe Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (pj_datum Q ∧ pj_datum (Links K) ∧ pj_datum (Links L) ∧
       po_observe (Links K) e K L ∧ po_observe (Links L) e K L ∧
       Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       (∀ (Y : Type) (R : Y → Y → Prop), pj_datum R ↔ ∃ a A B, po_observe R a A B) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (i j k : Y),
         Spine R i j k → (pj_three R ↔ Abelian R i j)) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  obtain ⟨q,a,b,k,l,_⟩ := pj_again h
  obtain ⟨_,_,pos,neg⟩ := (pj_selection q).mp h
  exact (po_fold h n _).1.mpr ((po_fold h m _).2.mpr
    ⟨q,a,b,k,l,pos,neg,fun _ _ => pj_exist,fun _ _ _ _ _ => pj_three_iff,po_fold h⟩)

#print axioms pj_datum
#print axioms pj_exist
#print axioms pj_equiv
#print axioms pj_selection
#print axioms pj_again
#print axioms pj_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
