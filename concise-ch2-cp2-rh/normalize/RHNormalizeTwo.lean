import RHNormalizeDense

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Even the blank input must have a local step. In this two-name
    example the marks coincide. The unit is live, normalizes and
    steps to itself. All perpendicular outputs exist. -/
theorem normalize_two :
    ∃ (Q : Bool → Bool → Prop) (e o : Bool),
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧ Origin Q o ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ x, PathTurn Q e e x o) ∧ LocalStep Q e e e e ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e e x u → LocalStep Q e e a v → Contact.Agree Q k u v) ∧
    (¬ ∃ u, LocalStep Q e e o u) ∧ ¬ ∃ i K L, rax_solution Q i K L := by
  let Q (x y : Bool) := x = true ∧ y = true
  have sym (x y : Bool) (h : Q x y) : Q y x := ⟨h.2,h.1⟩
  have hit (x y i j : Bool) (xi : Q x i) (yj : Q y j) : ∃ t, Q x t ∧ Q y t :=
    ⟨true,⟨xi.1,rfl⟩,⟨yj.1,rfl⟩⟩
  have ee : Q true true := ⟨rfl,rfl⟩
  have z : Origin Q false := fun _ h => Bool.noConfusion h.1
  have split (x : Bool) : Origin Q x ∨ Q x x := by
    cases x
    · exact .inl z
    exact .inr ee
  have rule := normalize_dense sym hit split
  have eq : Contact.A Q true true := .inl (fun _ => Iff.rfl)
  have id : Contact.Agree Q true true true := fun _ _ => Iff.rfl
  refine ⟨Q,true,false,sym,ee,rule,z,normalize_fixed sym rule,?_,
    ⟨true,ee,ee,id,true,true,true,true,eq,id,eq,id,ee,id,eq,id,id⟩,
    ?_,?_,normalize_exclude hit⟩
  · intro x
    refine ⟨fun _ _ => z _,?_⟩
    intro i j ie je miss
    exact (miss i (.inl (fun _ => Iff.rfl)) ⟨je.1,ie.1⟩).elim
  · rintro k x a u v ke _ same ⟨_,_,_,xu,_⟩ ⟨_,_,_,av,_⟩
    have kt := ke.1
    subst k
    exact fun t et => (xu t et).symm.trans ((same t et).trans (av t et))
  rintro ⟨_,d,de,_,_,a,b,c,_,_,oa,_,ab,ce,bc,_⟩
  have dt := de.1
  subst d
  exact z true ((oa true eq).mpr ((ab true eq).mpr ((bc true eq).mpr ce)))

#print axioms normalize_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
