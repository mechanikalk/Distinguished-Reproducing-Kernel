import RHActFiber
import RHCancelClosure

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


/-- Direct geometric selection on the normalized tests. The point
    law and the other hypotheses are listed separately. -/
theorem act_from_box (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) :
    let A (x y : X) := ∀ p q z, AreaResponse Q x y p z ↔ AreaResponse Q x y q z
    let B (x y : X) := ∃ o n, Origin A o ∧ IntrinsicSum A x n o ∧ A n y
    ¬ Equivalent A B ∧ (Equivalent Q A ∨ Equivalent Q B) ∧
    ∀ R : X → X → Prop, (∀ x y p z, AreaResponse Q x y p z ↔ AreaResponse R x y p z) ↔
      (Equivalent R A ∨ Equivalent R B) := by
  obtain ⟨_,_,_,s⟩ := cancel_criterion.mpr ⟨point,geo⟩
  exact act_fiber s

/-- The cubic formula for the rule constructed by comparing areas. -/
theorem act_formula (s : rax_solution Q e K L) :
    ∃ o, Origin Q o ∧
    (∀ x y, ∃ n r c, IntrinsicSum Q x n o ∧ ap_value Q e o x y r ∧ ac_shift Q e o r c) ∧
    ∀ x y n r c, IntrinsicSum Q x n o → ap_value Q e o x y r → ac_shift Q e o r c →
    (∀ p z, AreaResponse Q x y p z ↔ am_mul Q e o c p z) ∧
    ((SameRow Q c o ∧ ∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ Origin Q z) ∨
      (¬ SameRow Q c o ∧ ∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ am_mul Q e o c z p)) := by
  obtain ⟨o,zero,total,eq⟩ := act_cubic s
  refine ⟨o,zero,total,?_⟩
  intro x y n r c neg read pow
  obtain ⟨a,b⟩ := eq x y n r c neg read pow
  exact ⟨fun p z => ((act_geometry s).1 x y p z).trans (a p z),b⟩

/-- A solution exists on the input. Every permitted scalar
    presentation of the common area rule has the same formula. -/
theorem act_datum (h : Concise.ContactInput.datum Q) :
    (∃ e K L, rax_solution Q e K L ∧ DistinctAxis Q e) ∧
    (let C := AreaResponse Q
    let B := fun x y p z => ∃ o n, Origin Q o ∧ IntrinsicSum Q x n o ∧
      (((∀ t r, C n y t r ↔ Origin Q r) ∧ Origin Q z) ∨
       (¬ (∀ t r, C n y t r ↔ Origin Q r) ∧ C n y z p))
    (∀ x y p z, C x y p z ↔ CellAction Q (CalFirst (Contact.Agree Q)) x y p z) ∧
    (∀ x y p z, B x y p z ↔ CellAction Q (CalSecond (Contact.Agree Q)) x y p z) ∧
    ∀ i U V, rax_solution Q i U V ↔
      (∀ p z, B i i p z ↔ Origin Q z) ∧
      (∀ x y a, U x y a ↔ C x y i a) ∧ (∀ x y a, V x y a ↔ B x y i a)) ∧
    ∀ e K L, rax_solution Q e K L →
    ∃ o, Origin Q o ∧
    (∀ x y, ∃ n r c, IntrinsicSum Q x n o ∧ ap_value Q e o x y r ∧ ac_shift Q e o r c) ∧
    ∀ x y n r c, IntrinsicSum Q x n o → ap_value Q e o x y r → ac_shift Q e o r c →
    (∀ p z, AreaResponse Q x y p z ↔ am_mul Q e o c p z) ∧
    ((SameRow Q c o ∧ ∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ Origin Q z) ∨
      (¬ SameRow Q c o ∧ ∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ am_mul Q e o c z p)) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  exact ⟨⟨e,K,L,s,pin⟩,act_geometry s,fun _ _ _ t => act_formula t⟩

/-- Record the geometric result and the formula after proving both. -/
theorem act_record (s : rax_solution Q e K L) :
    hs_member K L ((let A (x y : X) := ∀ p q z, AreaResponse Q x y p z ↔ AreaResponse Q x y q z
    let B (x y : X) := ∃ o n, Origin A o ∧ IntrinsicSum A x n o ∧ A n y
    ¬ Equivalent A B ∧ (Equivalent Q A ∨ Equivalent Q B) ∧
    ∀ R : X → X → Prop, (∀ x y p z, AreaResponse Q x y p z ↔ AreaResponse R x y p z) ↔
      (Equivalent R A ∨ Equivalent R B)) ∧
    (∃ o, Origin Q o ∧
    (∀ x y, ∃ n r c, IntrinsicSum Q x n o ∧ ap_value Q e o x y r ∧ ac_shift Q e o r c) ∧
    ∀ x y n r c, IntrinsicSum Q x n o → ap_value Q e o x y r → ac_shift Q e o r c →
    (∀ p z, AreaResponse Q x y p z ↔ am_mul Q e o c p z) ∧
    ((SameRow Q c o ∧ ∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ Origin Q z) ∨
      (¬ SameRow Q c o ∧ ∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ am_mul Q e o c z p)))) :=
  (hs_member_rule s _).mp ⟨act_fiber s,act_formula s⟩

/-- A concrete instance without a free point type, arithmetic,
    geometry or proof parameter. -/
theorem act_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
    Concise.ContactInput.datum Q ∧ rax_solution Q e K L ∧
    hs_member K L ((let A (x y : X) := ∀ p q z, AreaResponse Q x y p z ↔ AreaResponse Q x y q z
    let B (x y : X) := ∃ o n, Origin A o ∧ IntrinsicSum A x n o ∧ A n y
    ¬ Equivalent A B ∧ (Equivalent Q A ∨ Equivalent Q B) ∧
    ∀ R : X → X → Prop, (∀ x y p z, AreaResponse Q x y p z ↔ AreaResponse R x y p z) ↔
      (Equivalent R A ∨ Equivalent R B)) ∧
    (∃ o, Origin Q o ∧
    (∀ x y, ∃ n r c, IntrinsicSum Q x n o ∧ ap_value Q e o x y r ∧ ac_shift Q e o r c) ∧
    ∀ x y n r c, IntrinsicSum Q x n o → ap_value Q e o x y r → ac_shift Q e o r c →
    (∀ p z, AreaResponse Q x y p z ↔ am_mul Q e o c p z) ∧
    ((SameRow Q c o ∧ ∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ Origin Q z) ∨
      (¬ SameRow Q c o ∧ ∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ am_mul Q e o c z p)))) := by
  obtain ⟨_,_,e,K,L,s,pin⟩ := hs_direct_entry
  exact ⟨_,_,e,K,L,hs_exact_criterion.mpr ⟨e,K,L,s,pin⟩,s,act_record s⟩

#print axioms act_from_box
#print axioms act_formula
#print axioms act_datum
#print axioms act_record
#print axioms act_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
