import BranchUnitScale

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

/-- Equal readings for opposite transitions force a unit reading,
    precisely when the endpoint readings coincide. -/
theorem branch_reverse_scale (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let pos := fun A => SameViews Q A ∧ ∃ z, A z z
    let respects := fun (F : (X → X → Prop) → X → X → Prop) =>
      (∀ R, SameViews Q R → pos (F R)) ∧
      (∀ R S, SameViews Q R → SameViews Q S → equal R S → equal (F R) (F S)) ∧
      ∀ R S, SameViews Q R → SameViews Q S →
        equal (ReadThrough Q (F R) (F S)) (F (ReadThrough Q R S))
    let edge := fun R S A => SameViews Q A ∧ equal (ReadThrough Q R A) S
    ∀ F, respects F → ∀ R S A B, SameViews Q R → edge R S A → edge S R B →
      (equal (F A) Q ↔ equal (F R) (F S)) ∧
      (equal (F A) (F B) ↔ equal (F R) (F S)) := by
  intro equal pos respects edge F law R S A B r a b
  obtain ⟨go,_,inverse⟩ := branch_edge_measure w ee F law
  have s := views_congr (views_product w.1 r a.1) a.2
  have check {U V T : X → X → Prop} (u : SameViews Q U) (e' : edge U V T) :
      equal (F T) Q ↔ equal (F U) (F V) := by
    obtain ⟨p,out⟩ := go U V T u e'
    have g := (law.1 U u).1
    have right := views_right_unit g
    constructor
    · intro id i j
      have eq := branch_product_congr (Q:=Q) (show equal (F U) (F U) from fun _ _ => Iff.rfl) id
      exact (right i j).symm.trans ((eq i j).symm.trans (out i j))
    intro uv
    exact branch_cancel_table w ee g p (views_self Q)
      (fun i j => (out i j).trans ((uv i j).symm.trans (right i j).symm))
  have fwd := check r a
  have rev := check s b
  refine ⟨fwd,?_,?_⟩
  · intro ab
    have h := law.1 A a.1
    have pair := (inverse R S A B r a b).1
    have eq := branch_product_congr (Q:=Q) (show equal (F A) (F A) from fun _ _ => Iff.rfl) ab
    exact fwd.mp (branch_positive_cancel w ee h.1 (views_self Q) h.2 ⟨e,ee⟩
      (fun i j => (eq i j).trans ((pair i j).trans (views_right_unit (views_self Q) i j).symm)))
  intro same i j
  exact (fwd.mpr same i j).trans (rev.mpr (fun k l => (same k l).symm) i j).symm

#print axioms branch_reverse_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
