import SignedLengthReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

/-- Rebuild from contacts and one coherent row of unit names.
    The geometric admission test is explicit. No response, ordered
    table or agreement with a proposed solution is part of that test. -/
def hs_rebuild (K : X → X → X → Prop) (x y z : X) :=
  ∃ e o f M D P, hs_unit K e ∧ (∀ i, hs_unit K i → SameRow (Links K) e i) ∧
    rw_marked (Links K) e o f M D P ∧
    ((¬ Links K e e ∧ hs_from_lengths (Links K) e o x y z) ∨
      (Links K e e ∧ hs_dual (hs_from_lengths (Links K) e o) x y z))

/-- Coherence of units suffices for the answer to be independent of
    the presenting mark, the chart, and the choice of turn. -/
theorem hs_rebuild_select (sol : rax_solution (Links K) e U V)
    (one : hs_unit K e) (coh : ∀ i, hs_unit K i → SameRow (Links K) e i) :
    (Equivalent (Links K) (Links U) → ∀ x y z, hs_rebuild K x y z ↔ U x y z) ∧
    (Equivalent (Links K) (Links V) → ∀ x y z, hs_rebuild K x y z ↔ V x y z) := by
  obtain ⟨o,f,M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have base := rax_same_mark sol (hs_lengths_solution w)
  constructor
  · intro d x y z
    constructor
    · rintro ⟨i,b,a,H,J,R,u,_,g,h⟩
      have s := hs_rebase_solution sol (coh i u)
      have off : ¬ Links K i i := fun k => (hs_face_order s).1 ((d i i).mp k)
      have cell := (h.resolve_right (fun p => off p.1)).2
      exact ((rax_same_mark s (hs_lengths_solution g)).1 x y z).mpr cell
    intro h
    exact ⟨e,o,f,M,D,P,one,coh,w,.inl
      ⟨fun k => (hs_face_order sol).1 ((d e e).mp k),(base.1 x y z).mp h⟩⟩
  intro d x y z
  constructor
  · rintro ⟨i,b,a,H,J,R,u,_,g,h⟩
    have s := hs_rebase_solution sol (coh i u)
    have on := (d i i).mpr (hs_face_order s).2
    have cell := (h.resolve_left (fun p => p.1 on)).2
    exact ((rax_same_mark s (hs_lengths_solution g)).2 x y z).mpr cell
  intro h
  exact ⟨e,o,f,M,D,P,one,coh,w,.inr ⟨(d e e).mpr (hs_face_order sol).2,(base.2 x y z).mp h⟩⟩

/-- The old table may differ at arbitrary entries. It need only
    retain the incidence relation and the unit names. -/
theorem hs_rebuild_restore (valid : hs_face K) (d : Equivalent (Links U) (Links K))
    (marks : ∀ i, hs_unit U i ↔ hs_unit K i) : ∀ x y z, hs_rebuild U x y z ↔ K x y z := by
  obtain ⟨e,h|h⟩ := hs_face_runs.mp valid
  · have sol : rax_solution (Links U) e K (hs_mate K) := (hs_input_faces h).mpr (.inl d)
    have one := (marks e).mpr ((hs_common_unit sol).1.mpr am_refl)
    exact (hs_rebuild_select sol one (fun i t => (hs_common_unit sol).1.mp ((marks i).mp t))).1 d
  have sol : rax_solution (Links U) e (hs_mate K) K := (hs_input_faces h).mpr (.inr d)
  have one := (marks e).mpr ((hs_common_unit sol).2.mpr am_refl)
  exact (hs_rebuild_select sol one (fun i t => (hs_common_unit sol).2.mp ((marks i).mp t))).2 d

theorem hs_rebuild_tests (valid : hs_face K) (s : hs_same_tests K U) :
    ∀ x y z, hs_rebuild U x y z ↔ K x y z :=
  hs_rebuild_restore valid s.2.2.1.reverse (fun i =>
    ⟨fun ⟨a,h⟩ => ⟨a,(s.1 a i).mpr h⟩,fun ⟨a,h⟩ => ⟨a,(s.1 a i).mp h⟩⟩)

theorem hs_rebuild_valid (h : hs_rebuild K x y z) :
    hs_face (hs_rebuild K) ∧ Equivalent (Links K) (Links (hs_rebuild K)) := by
  obtain ⟨e,o,f,M,D,P,one,coh,w,_⟩ := h
  have sol := hs_lengths_solution w
  have sel := hs_rebuild_select sol one coh
  rcases (hs_input_faces sol).mp sol with d|d
  · have eq := sel.1 d
    have r := hs_replace_tables sol eq (fun _ _ _ => Iff.rfl)
    exact ⟨(hs_face_of r).1,fun x y => (d x y).trans ((au_links eq) x y).symm⟩
  have eq := sel.2 d
  have r := hs_replace_tables sol (fun _ _ _ => Iff.rfl) eq
  exact ⟨(hs_face_of r).2,fun x y => (d x y).trans ((au_links eq) x y).symm⟩

theorem hs_rebuild_kept (h : hs_face K) : ∀ x y z, hs_rebuild K x y z ↔ K x y z :=
  hs_rebuild_restore h (fun _ _ => Iff.rfl) (fun _ => Iff.rfl)

/-- Idempotence holds for every ternary predicate, including the
    empty predicate. A second hit already exhibits a first hit. -/
theorem hs_rebuild_twice (K : X → X → X → Prop) (x y z : X) :
    hs_rebuild (hs_rebuild K) x y z ↔ hs_rebuild K x y z := by
  constructor
  · intro h
    have live : ∃ a b c, hs_rebuild K a b c := by
      obtain ⟨i,_,_,_,_,_,⟨a,r⟩,_⟩ := h
      exact ⟨a,a,i,r a⟩
    obtain ⟨a,b,c,r⟩ := live
    exact (hs_rebuild_kept (hs_rebuild_valid r).1 x y z).mp h
  intro h
  exact (hs_rebuild_kept (hs_rebuild_valid h).1 x y z).mpr h

/-- The only excluded fixed predicate has no entries. The test
    inside the operation still includes the marked contact geometry. -/
theorem hs_rebuild_fixed :
    hs_face K ↔ (∃ x y z, K x y z) ∧ (∀ x y z, hs_rebuild K x y z ↔ K x y z) := by
  constructor
  · intro h
    obtain ⟨e,a,r⟩ := hs_face_unit h
    exact ⟨⟨a,a,e,r a⟩,hs_rebuild_kept h⟩
  rintro ⟨⟨x,y,z,hit⟩,eq⟩
  have valid := (hs_rebuild_valid ((eq x y z).mpr hit)).1
  obtain ⟨Q,e,L,s|s⟩ := hs_face_iff.mp valid
  · exact (hs_face_of (hs_replace_tables s (fun a b c => (eq a b c).symm)
      (fun _ _ _ => Iff.rfl))).1
  exact (hs_face_of (hs_replace_tables s (fun _ _ _ => Iff.rfl)
    (fun a b c => (eq a b c).symm))).2

theorem hs_rebuild_empty (empty : ∀ x y z, ¬ K x y z) :
    ∀ x y z, hs_rebuild K x y z ↔ K x y z := by
  intro x y z
  constructor
  · rintro ⟨i,_,_,_,_,_,⟨a,r⟩,_⟩
    exact (empty a a i (r a)).elim
  exact fun h => (empty x y z h).elim

#print axioms hs_rebuild
#print axioms hs_rebuild_select
#print axioms hs_rebuild_restore
#print axioms hs_rebuild_tests
#print axioms hs_rebuild_valid
#print axioms hs_rebuild_kept
#print axioms hs_rebuild_twice
#print axioms hs_rebuild_fixed
#print axioms hs_rebuild_empty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
