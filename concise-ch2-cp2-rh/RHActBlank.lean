import RHActSelection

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

/-- Holding the third input fixed preserves the forward test. -/
theorem act_constant (h : ∀ x y, (∀ p, ∃ z, F x y p z) ∧
    (∀ p u v, F x y p u → Contact.Row Q u v → F x y p v) ∧
    ∀ k p q u v, ¬ Origin Q k → F x y p u → F x y q v →
      Contact.Agree Q k p q → Contact.Agree Q k u v) (e : X) :
    ∀ x y, (∀ _ : X, ∃ z, F x y e z) ∧
    (∀ (_ : X) u v, F x y e u → Contact.Row Q u v → F x y e v) ∧
    ∀ k p q u v, ¬ Origin Q k → F x y e u → F x y e v →
      Contact.Agree Q k p q → Contact.Agree Q k u v := by
  intro x y
  obtain ⟨all,rows,pass⟩ := h x y
  exact ⟨fun _ => all e,fun _ => rows e,
    fun k _ _ u v nk a b _ => pass k e e u v nk a b (fun _ _ => Iff.rfl)⟩

/-- The candidate which ignores the argument after observing a
    single unit passes all the forward checks at that unit. -/
theorem act_one_fails (s : rax_solution Q e K L) :
    ∃ F G : X → X → X → X → Prop,
    let pass (T : X → X → X → X → Prop) :=
      ∀ x y, (∀ p, ∃ z, T x y p z) ∧
        (∀ p u v, T x y p u → Contact.Row Q u v → T x y p v) ∧
        ∀ k p q u v, ¬ Origin Q k → T x y p u → T x y q v →
          Contact.Agree Q k p q → Contact.Agree Q k u v
    let test (i : X) := ∃ o, Origin Q o ∧ (Q i i ∨ ∃ n, IntrinsicSum Q i n o ∧ Q n i) ∧
      Concise.ContactInput.observe Q i (fun x y z => F x y i z) (fun x y z => G x y i z)
    pass F ∧ pass G ∧ test e ∧
    ¬ ((∀ x y p z, F x y p z ↔ CellAction Q (CalFirst (Contact.Agree Q)) x y p z) ∧
    (∀ x y p z, G x y p z ↔ CellAction Q (CalSecond (Contact.Agree Q)) x y p z)) := by
  refine ⟨(fun x y _ z => CellAction Q (CalFirst (Contact.Agree Q)) x y e z),
    (fun x y _ z => CellAction Q (CalSecond (Contact.Agree Q)) x y e z),?_⟩
  intro pass test
  obtain ⟨fa,ga⟩ := act_agreement s
  refine ⟨act_constant fa e,act_constant ga e,?_,?_⟩
  · exact (act_test s).mpr (cancel_graph s (fun x y z => (act_read s x y z).1)
      (fun x y z => (act_read s x y z).2))
  rintro ⟨first,second⟩
  obtain ⟨i,U,V,t,_,_,diff⟩ := act_opposite s
  exact diff ⟨fun x y z => (act_read s x y z).1.symm.trans
      ((first x y i z).trans (act_read t x y z).1),
    fun x y z => (act_read s x y z).2.symm.trans
      ((second x y i z).trans (act_read t x y z).2)⟩

/-- Every blank is fixed, independently of the unit. -/
theorem act_blank (s : rax_solution Q e K L) :
    ∀ x y p z, Origin Q p →
    (CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ Origin Q z) ∧
    (CellAction Q (CalSecond (Contact.Agree Q)) x y p z ↔ Origin Q z) := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  intro x y p z zero
  obtain ⟨⟨a,ka,_⟩,b,lb,_⟩ := ac_total w x y
  have vanish {c : X} (ax : Aligned Q e c) : am_mul Q e o c p z ↔ Origin Q z :=
    ⟨fun m => (am_is_zero w).mpr ((am_zero w m).mpr (.inr ((am_is_zero w).mp zero))),
     fun h => am_move w (am_zero_right w ax) am_refl
       (am_rev ((am_is_zero w).mp zero)) (am_rev ((am_is_zero w).mp h))⟩
  have cell := act_cell s (ra_origin w) x y p z
  have left := (k x y a).mpr ka
  have right := (l x y b).mpr lb
  obtain ⟨ca,cu,_⟩ := compact_entries w k
  obtain ⟨ba,bu,_⟩ := partner_entries w l
  exact ⟨cell.1.trans ((act_apply w cu left).trans (vanish (ca _ _ _ left))),
    cell.2.trans ((act_apply w bu right).trans (vanish (ba _ _ _ right)))⟩

#print axioms act_constant
#print axioms act_one_fails
#print axioms act_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
