import OPNameLink

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The whole row used as a key can be compared on all names
    or just on the old values, using the constant names. -/
theorem op_name_read (e : X) {R S : X → X → Prop}
    {T U : (X → X) → (X → X) → Prop}
    (tr : ∀ x y, T x y ↔ R (x e) (y e)) (us : ∀ x y, U x y ↔ S (x e) (y e)) :
    ∀ x y, ReadThrough (OPNames Q e) T U x y ↔ ReadThrough Q R S (x e) (y e) := by
  intro x y
  constructor
  · rintro ⟨i,row,hit⟩
    exact ⟨i e,fun a => (tr x (fun _ => a)).symm.trans (row (fun _ => a)),(us i y).mp hit⟩
  rintro ⟨i,row,hit⟩
  exact ⟨fun _ => i,fun a => (tr x a).trans (row (a e)),(us (fun _ => i) y).mpr hit⟩

theorem op_name_local (e : X) (back :
    ∀ u x, Q u u → Contact.A Q u x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q u a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) u a)) :
    ∀ u x, OPNames Q e u u → Contact.A (OPNames Q e) u x →
      ∃ T, (SameViews (OPNames Q e) T ∨ ∀ i j, ¬ T i j) ∧
        ∀ S, SameViews (OPNames Q e) S → ∀ a, Contact.A (OPNames Q e) u a →
          (S x a ↔ ReadThrough (OPNames Q e) T (ReadThrough (OPNames Q e) S T) u a) := by
  intro u x uu ux
  obtain ⟨T,kind,read⟩ := back (u e) (x e) uu (op_name_axis.mp ux)
  refine ⟨OPNames T e,kind.imp (op_name_views_up e) (fun empty i j => empty (i e) (j e)),?_⟩
  intro S views a ua
  obtain ⟨R,old,sr⟩ := op_name_views_down e views
  have tt : ∀ i j, OPNames T e i j ↔ T (i e) (j e) := fun _ _ => Iff.rfl
  have inside := op_name_read (Q := Q) e sr tt
  exact ((sr x a).trans (read R old (a e) (op_name_axis.mp ua))).trans
    (op_name_read (Q := Q) e tt inside u a).symm

/-- Evaluation at the origin gives another complete table. Its
    constant origin and identity are different names of a row on every axis. -/
theorem op_name_repeat (ee : Q e e) (zero : Origin Q o)
    (entries : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (back : ∀ u x, Q u u → Contact.A Q u x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q u a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) u a)) :
    ∃ a K L b c, OPNames Q o a a ∧ rax_solution (OPNames Q o) a K L ∧
      Origin (OPNames Q o) b ∧ (∀ u, Contact.A (OPNames Q o) u b) ∧
      Contact.Row (OPNames Q o) c b ∧ ¬ c = b := by
  let a := fun _ : X => e
  let b := fun _ : X => o
  have aa : OPNames Q o a a := ee
  obtain ⟨_,all⟩ := polar_select (Q := OPNames Q o)
    ⟨⟨a,a,aa⟩,op_name_entries o entries,op_name_local o back⟩
  obtain ⟨sol,_⟩ := all a aa
  have agree : Contact.Row (OPNames Q o) (fun x => x) b := fun _ => Iff.rfl
  have blank : Origin (OPNames Q o) b := fun v => zero (v o)
  have axis : ∀ u, Contact.A (OPNames Q o) u b := fun _ => .inr (fun ⟨v,_,bv⟩ => blank v bv)
  have miss : ∀ c : X → X, c = b → ¬ Q (c e) e := by
    intro c same
    subst c
    exact zero e
  exact ⟨a,_,_,b,fun x => x,aa,sol,blank,axis,agree,fun same => miss (fun x => x) same ee⟩

#print axioms op_name_read
#print axioms op_name_local
#print axioms op_name_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
