import BranchDistinctImages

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

/-- The two roots of each live table record the two answers. Squaring
    recovers the preceding table, and comparison with its oriented
    root recovers the answer. -/
theorem branch_report (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    ∃ name : (X → X → Prop) → Prop → X → X → Prop,
      (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
        (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q)) := by
  intro equal root
  obtain ⟨lift,up,agree⟩ := branch_orientation w ee face turn
  let other := fun A => ReadThrough Q (lift A) (Links K)
  let name := fun A (p : Prop) i j => (p ∧ lift A i j) ∨ (¬ p ∧ other A i j)
  have report (A : X → X → Prop) (a : SameViews Q A) (p : Prop) (hp : p ∨ ¬ p) :
      root A (name A p) ∧ (p ↔ equal (name A p) (lift A)) := by
    have first := up A a
    obtain ⟨second,apart⟩ := branch_exchange w ee face sq miss _ first.1
    have change (U : X → X → Prop) (u : root A U) (eq : equal (name A p) U) :
        root A (name A p) :=
      ⟨views_congr u.1 (fun i j => (eq i j).symm),
        fun i j => (branch_product_congr (Q:=Q) eq eq i j).trans (u.2 i j)⟩
    have gate := branch_gate X p p (lift A) (other A) Q Q
    rcases hp with yes|no
    · exact ⟨change _ first (gate.1 yes),gate.1,fun _ => yes⟩
    have alt : root A (other A) := ⟨second.1,fun i j => (second.2 i j).trans (first.2 i j)⟩
    exact ⟨change _ alt (gate.2.1 no),gate.1,fun eq =>
      (apart (fun i j => (eq i j).symm.trans (gate.2.1 no i j))).elim⟩
  refine ⟨name,fun A a p hp => (report A a p hp).1,?_⟩
  intro A B a b p q hp hq
  constructor
  · intro eq
    obtain ⟨u,readA⟩ := report A a p hp
    obtain ⟨v,readB⟩ := report B b q hq
    have ab : equal A B := fun i j => (u.2 i j).symm.trans
      ((branch_product_congr (Q:=Q) eq eq i j).trans (v.2 i j))
    have same := (agree A B a b).mpr ab
    exact ⟨ab,fun yes => readB.mpr (fun i j => (eq i j).symm.trans
      ((readA.mp yes i j).trans (same i j))),
      fun yes => readA.mpr (fun i j => (eq i j).trans
        ((readB.mp yes i j).trans (same i j).symm))⟩
  rintro ⟨ab,pq⟩
  have same := (agree A B a b).mpr ab
  have alt : equal (other A) (other B) :=
    branch_product_congr (Q:=Q) same (show equal (Links K) (Links K) from fun _ _ => Iff.rfl)
  exact (branch_gate X p q (lift A) (other A) (lift B) (other B)).2.2 pq same alt

#print axioms branch_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
