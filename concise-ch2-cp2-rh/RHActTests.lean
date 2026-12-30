import RHActBlank
import RHActDual

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


variable {F G : X → X → X → X → Prop}

/-- When the blank is fixed, comparison of this input with itself
    excludes every additional output except another blank. -/
theorem act_null (sym : ∀ x y, Q x y → Q y x)
    (pass : ∀ x y, (∀ p, ∃ z, F x y p z) ∧
    (∀ p u v, F x y p u → Contact.Row Q u v → F x y p v) ∧
    ∀ k p q u v, ¬ Origin Q k → F x y p u → F x y q v →
      Contact.Agree Q k p q → Contact.Agree Q k u v) (zero : Origin Q o) (oo : F x y o o) :
    F x y o z ↔ Origin Q z := by
  refine ⟨?_,fun h => (pass x y).2.1 o o z oo
    (fun t => ⟨fun q => (zero t q).elim,fun q => (h t q).elim⟩)⟩
  intro oz t zt
  have nt : ¬ Origin Q t := fun h => h z (sym _ _ zt)
  have zo := (pass x y).2.2 t o o z o nt oz oo (fun _ _ => Iff.rfl)
  exact zero t ((zo t (.inl (fun _ => Iff.rfl))).mp zt)

/-- A fixed blank and one observation give an equivalent test.
    The two-unit proof has already derived the fixed blank. -/
theorem act_with_blank (s : rax_solution Q e K L) (F G : X → X → X → X → Prop) :
    let pass (T : X → X → X → X → Prop) :=
      ∀ x y, (∀ p, ∃ z, T x y p z) ∧
        (∀ p u v, T x y p u → Contact.Row Q u v → T x y p v) ∧
        ∀ k p q u v, ¬ Origin Q k → T x y p u → T x y q v →
          Contact.Agree Q k p q → Contact.Agree Q k u v
    let test (i : X) := ∃ o, Origin Q o ∧ (Q i i ∨ ∃ n, IntrinsicSum Q i n o ∧ Q n i) ∧
      Concise.ContactInput.observe Q i (fun x y z => F x y i z) (fun x y z => G x y i z)
    (pass F ∧ pass G ∧ (∀ x y o, Origin Q o → F x y o o ∧ G x y o o) ∧
      ∃ i, test i) ↔
    (∀ x y p z, F x y p z ↔ CellAction Q (CalFirst (Contact.Agree Q)) x y p z) ∧
    (∀ x y p z, G x y p z ↔ CellAction Q (CalSecond (Contact.Agree Q)) x y p z) := by
  intro pass test
  constructor
  · rintro ⟨left,right,fix,i,obs⟩
    have t := (act_test s).mp obs
    obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp t)
    have zero := ra_origin w
    have io : ¬ Contact.Row Q i o := am_one_live w
    have live := act_read t
    have nul (x y z : X) := act_blank t x y o z zero
    obtain ⟨fa,ga⟩ := act_agreement t
    exact ⟨act_columns w left fa io (fun x y a => (live x y a).1.symm)
        (fun x y a => (act_null w.1 left zero (fix x y o zero).1).trans (nul x y a).1.symm),
      act_columns w right ga io (fun x y a => (live x y a).2.symm)
        (fun x y a => (act_null w.1 right zero (fix x y o zero).2).trans (nul x y a).2.symm)⟩
  intro eq
  obtain ⟨left,right,i,_,_,obs,_⟩ := (act_select s F G).mpr eq
  refine ⟨left,right,?_,i,obs⟩
  intro x y o zero
  have blank := act_blank s x y o o zero
  exact ⟨(eq.1 x y o o).mpr (blank.1.mpr zero),(eq.2 x y o o).mpr (blank.2.mpr zero)⟩

/-- Both branches of the inverse statement occur. The partner
    at the unit is zero, whereas its opposed cell inverts the
    nonzero compact action at the unit. -/
theorem act_pole (s : rax_solution Q e K L) :
    ∀ n o, Origin Q o → IntrinsicSum Q n e o →
    ((∀ p z, CellAction Q (CalFirst (Contact.Agree Q)) n e p z ↔ Origin Q z) ∧
      (∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) e e p z ↔ Origin Q z)) ∧
    (∀ p z, CellAction Q (CalFirst (Contact.Agree Q)) e e p z ↔ CellAction Q (CalSecond (Contact.Agree Q)) n e z p) := by
  intro n o zero ne
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have vanishes := (act_links s e e).2.mp (hs_face_order s).2
  have live := fun h => (hs_face_order s).1 ((act_links s e e).1.mpr h)
  have first := (act_dual s n e e o zero ne).resolve_right (fun t => t.2.1 vanishes)
  have second := (act_dual s e n e o zero (an_swap w ne)).resolve_left (fun t => live t.1)
  exact ⟨first,second.2.2⟩

#print axioms act_null
#print axioms act_with_blank
#print axioms act_pole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
