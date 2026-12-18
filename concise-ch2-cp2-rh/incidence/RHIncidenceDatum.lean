import RHIncidenceOpposite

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

/-- Exact equivalence at the same mark, allowing either sign. Every
    variable bound on the right is a point, apart from the local
    abbreviation T for an explicit formula in the original Q. -/
theorem incidence_mark :
    (∃ K L, rax_solution Q e K L ∧ DistinctAxis Q e) ↔
    let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x, Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k) ∧
    (∀ x y, T x y → T y x) ∧ T e e ∧ (∀ x, Contact.A T e x ↔ PathAxis T e x) ∧
    ∃ f, T f f ∧ (∀ x, Contact.A T f x ↔ PathAxis T f x) ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v) := by
  let T := PathLevel Q e
  constructor
  · rintro ⟨K,L,s,pin⟩
    obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
    obtain ⟨loop,side,back⟩ := incidence_level w
    obtain ⟨_,v⟩ := shear_transfer w side
    obtain ⟨U,V,obs⟩ := rax_exists v
    have valid : rax_solution T e U V := rax_recover.mpr ⟨⟨_,_,_,_,_,v⟩,obs⟩
    exact ⟨back,incidence_names.mp (fun {_ _} a b => bare_change w pin side a b),
      incidence_criterion.mp ⟨loop,U,V,valid⟩⟩
  rintro ⟨back,names,tests⟩
  obtain ⟨_,K,L,s⟩ := incidence_criterion.mpr tests
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have pin : DistinctAxis T e := incidence_names.mpr names
  have side : Equivalent T Q ∨ Equivalent (po_flip T o) Q := by
    rcases back with loop|op
    · exact .inl (fun _ _ => ⟨fun h => (h.resolve_right (fun a => a.1 loop)).2,
        fun h => .inl ⟨loop,h⟩⟩)
    exact .inr (fun x y => (incidence_opposite w x y).trans (op x y).symm)
  obtain ⟨_,v⟩ := shear_transfer w side
  obtain ⟨U,V,obs⟩ := rax_exists v
  exact ⟨U,V,rax_recover.mpr ⟨⟨_,_,_,_,_,v⟩,obs⟩,fun {_ _} a b => bare_change w pin side a b⟩

/-- The entire archived datum has a point-only characterization.
    The directional, local and exact naming conditions are visible. -/
theorem incidence_datum :
    Concise.ContactInput.datum Q ↔ ∃ e, let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x, Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k) ∧
    (∀ x y, T x y → T y x) ∧ T e e ∧ (∀ x, Contact.A T e x ↔ PathAxis T e x) ∧
    ∃ f, T f f ∧ (∀ x, Contact.A T f x ↔ PathAxis T f x) ∧
    (∀ x, ∃ u v, LocalStep T e f x u ∧ PathTurn T f e x v) ∧
    (∀ k x a u v, T k e → Contact.A T e a → Contact.Agree T k x a →
      LocalStep T e f x u → LocalStep T e f a v → Contact.Agree T k u v) :=
  hs_exact_criterion.trans (exists_congr (fun _ => incidence_mark))

#print axioms incidence_mark
#print axioms incidence_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
