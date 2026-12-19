import BranchIndexOutput

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Shift by one full interval on a positive answer. The low and
    high halves are disjoint. With the new answer fixed the shift
    can be undone, so equality also recovers the old table. -/
theorem branch_append_bit (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let appendBit := fun D (p : Prop) U => ReadThrough Q U (choose p D Q)
    ∀ t b D, IntrinsicSum Q e e t → marks t b D →
      (∀ i U, marks t i U → ∀ p,
        (¬ p → marks t i (appendBit D p U)) ∧
        (p → ∀ k, IntrinsicSum Q b i k → marks t k (appendBit D p U))) ∧
      ∀ i j U V, marks t i U → marks t j V → ro_less Q e o i b → ro_less Q e o j b →
        ∀ p q, (p ∨ ¬ p) → (q ∨ ¬ q) →
          (equal (appendBit D p U) (appendBit D q V) ↔ (p ↔ q) ∧ equal U V) := by
  intro equal move marks choose appendBit t b D two v
  obtain ⟨_,_,read,pair⟩ := branch_marks w ee t two
  have hb := (read b D v).1
  have change (i : X) (U : X → X → Prop) (u : marks t i U) (p : Prop) :
      (¬ p → marks t i (appendBit D p U)) ∧
      (p → ∀ k, IntrinsicSum Q b i k → marks t k (appendBit D p U)) := by
    have gate := branch_gate X p p D Q D Q
    have fixed : equal U U := fun _ _ => Iff.rfl
    constructor
    · intro no
      have eq := branch_product_congr (Q:=Q) fixed (gate.2.1 no)
      exact branch_marks_move Q e o _ _ _ _ u (fun x y =>
        (views_right_unit u.1 x y).symm.trans (eq x y).symm)
    intro yes k sum
    have eq := branch_product_congr (Q:=Q) fixed (gate.1 yes)
    exact branch_marks_move Q e o _ _ _ _ ((pair i b U D u v).2.2.1 k (an_swap w sum))
      (fun x y => (eq x y).symm)
  have apart (i j : X) (U V : X → X → Prop) (u : marks t i U) (z : marks t j V)
      (lt : ro_less Q e o i b) (p q : Prop) (no : ¬ p) (yes : q) :
      ¬ equal (appendBit D p U) (appendBit D q V) := by
    intro eq
    obtain ⟨k,bj⟩ := (an_group w).reversible.toProbeSum.total b j
    have ik := (pair i k _ _ ((change i U u p).1 no) ((change j V z q).2 yes k bj)).1.mp eq
    exact branch_lower w hb (read j V z).1 bj (ro_lt_rows w lt ik am_refl)
  refine ⟨change,?_⟩
  intro i j U V u z ib jb p q dp dq
  have gate := branch_gate X p q D Q D Q
  have same (pq : p ↔ q) := gate.2.2 pq (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
  refine ⟨?_,fun h => branch_product_congr h.2 (same h.1)⟩
  intro eq
  have pq : p ↔ q :=
    ⟨fun yes => dq.resolve_right (fun no => apart j i V U z u jb q p no yes
      (fun x y => (eq x y).symm)),fun yes => dp.resolve_right (fun no => apart i j U V u z ib p q no yes eq)⟩
  have live : SameViews Q (choose p D Q) := by
    rcases dp with yes|no
    · exact views_congr v.1 (fun x y => (gate.1 yes x y).symm)
    exact views_congr (views_self Q) (fun x y => (gate.2.1 no x y).symm)
  have moveV := branch_product_congr (Q:=Q) (show equal V V from fun _ _ => Iff.rfl) (same pq)
  refine ⟨pq,branch_cancel_table w ee live u.1 z.1 ?_⟩
  exact fun x y => (branch_commute w ee live u.1 x y).trans
    ((eq x y).trans ((moveV x y).symm.trans (branch_commute w ee z.1 live x y)))

#print axioms branch_append_bit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
