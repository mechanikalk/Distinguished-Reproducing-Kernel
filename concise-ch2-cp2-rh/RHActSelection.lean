import RHActAgreement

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

/-- The unit test uses only incidence and the additive opposite.
    The earlier observation rule is applied at that unit. -/
theorem act_test (s : rax_solution Q e K L) :
    (∃ o, Origin Q o ∧ (Q i i ∨ ∃ n, IntrinsicSum Q i n o ∧ Q n i) ∧
    Concise.ContactInput.observe Q i (fun x y z => F x y i z) (fun x y z => G x y i z)) ↔ rax_solution Q i (fun x y z => F x y i z) (fun x y z => G x y i z) := by
  constructor
  · rintro ⟨b,zero,hit,obs⟩
    exact hs_literal_solution.mpr ⟨un_support.mpr ((act_unit s zero).mpr hit),obs⟩
  intro t
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact ⟨o,ra_origin w,(act_unit s (ra_origin w)).mp ⟨_,_,t⟩,(hs_literal_solution.mp t).2⟩

theorem act_extend (h : ∀ x y, (∀ p, ∃ z, F x y p z) ∧
    (∀ p u v, F x y p u → Contact.Row Q u v → F x y p v) ∧
    ∀ k p q u v, ¬ Origin Q k → F x y p u → F x y q v →
      Contact.Agree Q k p q → Contact.Agree Q k u v)
    (eq : ∀ x y p z, G x y p z ↔ F x y p z) :
    ∀ x y, (∀ p, ∃ z, G x y p z) ∧
    (∀ p u v, G x y p u → Contact.Row Q u v → G x y p v) ∧
    ∀ k p q u v, ¬ Origin Q k → G x y p u → G x y q v →
      Contact.Agree Q k p q → Contact.Agree Q k u v := by
  intro x y
  obtain ⟨all,rows,keep⟩ := h x y
  exact ⟨fun p => (all p).imp (fun z => (eq x y p z).mpr),
    fun p u v a b => (eq x y p v).mpr (rows p u v ((eq x y p u).mp a) b),
    fun k p q u v live a b =>
      keep k p q u v live ((eq x y p u).mp a) ((eq x y q v).mp b)⟩

/-- Two observations at different unit rows determine a total
    rule preserving the directional comparisons. The input test mentions no powers, scalar action or
    coordinates. Agreement is tested on the original directions. -/
theorem act_select (s : rax_solution Q e K L) (F G : X → X → X → X → Prop) :
    let pass (T : X → X → X → X → Prop) :=
      ∀ x y, (∀ p, ∃ z, T x y p z) ∧
        (∀ p u v, T x y p u → Contact.Row Q u v → T x y p v) ∧
        ∀ k p q u v, ¬ Origin Q k → T x y p u → T x y q v →
          Contact.Agree Q k p q → Contact.Agree Q k u v
    let test (i : X) := ∃ o, Origin Q o ∧ (Q i i ∨ ∃ n, IntrinsicSum Q i n o ∧ Q n i) ∧
      Concise.ContactInput.observe Q i (fun x y z => F x y i z) (fun x y z => G x y i z)
    (pass F ∧ pass G ∧ ∃ i j, ¬ Contact.Row Q i j ∧ test i ∧ test j) ↔
    (∀ x y p z, F x y p z ↔ CellAction Q (CalFirst (Contact.Agree Q)) x y p z) ∧
    (∀ x y p z, G x y p z ↔ CellAction Q (CalSecond (Contact.Agree Q)) x y p z) := by
  intro pass test
  obtain ⟨fa,ga⟩ := act_agreement s
  constructor
  · rintro ⟨left,right,i,j,diff,one,two⟩
    obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
    have u := act_read ((act_test s).mp one)
    have v := act_read ((act_test s).mp two)
    exact ⟨act_columns w left fa diff (fun x y z => (u x y z).1.symm)
        (fun x y z => (v x y z).1.symm),
      act_columns w right ga diff (fun x y z => (u x y z).2.symm)
        (fun x y z => (v x y z).2.symm)⟩
  rintro ⟨first,second⟩
  have obs {i : X} {A B : X → X → X → Prop} (t : rax_solution Q i A B) : test i :=
    (act_test s).mpr (cancel_graph t
      (fun x y z => (first x y i z).trans (act_read t x y z).1)
      (fun x y z => (second x y i z).trans (act_read t x y z).2))
  obtain ⟨i,_,_,t,ne,_⟩ := act_opposite s
  exact ⟨act_extend fa first,act_extend ga second,e,i,ne,obs s,obs t⟩

/-- The formal datum supplies the setting. The exact response is
    then characterized on all four slots with no mark parameter. -/
theorem act_selection (h : Concise.ContactInput.datum Q) (F G : X → X → X → X → Prop) :
    let pass (T : X → X → X → X → Prop) :=
      ∀ x y, (∀ p, ∃ z, T x y p z) ∧
        (∀ p u v, T x y p u → Contact.Row Q u v → T x y p v) ∧
        ∀ k p q u v, ¬ Origin Q k → T x y p u → T x y q v →
          Contact.Agree Q k p q → Contact.Agree Q k u v
    let test (i : X) := ∃ o, Origin Q o ∧ (Q i i ∨ ∃ n, IntrinsicSum Q i n o ∧ Q n i) ∧
      Concise.ContactInput.observe Q i (fun x y z => F x y i z) (fun x y z => G x y i z)
    (pass F ∧ pass G ∧ ∃ i j, ¬ Contact.Row Q i j ∧ test i ∧ test j) ↔
    (∀ x y p z, F x y p z ↔ CellAction Q (CalFirst (Contact.Agree Q)) x y p z) ∧
    (∀ x y p z, G x y p z ↔ CellAction Q (CalSecond (Contact.Agree Q)) x y p z) := by
  obtain ⟨_,_,_,s,_⟩ := hs_exact_criterion.mp h
  exact act_select s F G

#print axioms act_test
#print axioms act_extend
#print axioms act_select
#print axioms act_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
