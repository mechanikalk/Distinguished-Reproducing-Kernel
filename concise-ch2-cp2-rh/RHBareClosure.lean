import RHBareTables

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


/-- Record the proved formula, exact return, all table readings
    and the record rule itself. The converse reads the actual
    solution with distinct names, without appealing to its own rule. -/
theorem bare_record :
    Concise.ContactInput.datum Q ↔
    ∃ (e : X) (K L : X → X → X → Prop),
    rax_solution Q e K L ∧ hs_member K L (
    (∃ e o, Origin Q o ∧ DistinctAxis Q e ∧ ContactLevel Q e e ∧
    (∀ x y p, ∃ a, ∀ z, ContactArea (ContactLevel Q) x y p z ↔ Contact.Row Q z a) ∧
    (∀ x y p z, ContactArea (ContactLevel Q) x y p z ↔ ∀ u v k l i j, ContactColumn (ContactLevel Q) x y u i → ContactColumn (ContactLevel Q) x y v j →
      ∃ t, ContactMinor (ContactLevel Q) u v k l z t ∧ ContactMinor (ContactLevel Q) i j k l p t) ∧
    (∀ x y, ∃ r c, ap_value Q e o x y r ∧ ac_shift Q e o r c) ∧
    ∀ x y r c, ap_value Q e o x y r → ac_shift Q e o r c →
      ∀ p z, ContactArea (ContactLevel Q) x y p z ↔ am_mul Q e o c p z) ∧
    (let A (T : X → X → Prop) (x y : X) :=
      ∀ p q z, ContactArea (ContactLevel T) x y p z ↔ ContactArea (ContactLevel T) x y q z
    let B (T : X → X → Prop) (x y : X) :=
      ∃ b n, Origin (A T) b ∧ IntrinsicSum (A T) y n b ∧ A T x n
    let ret (T : X → X → Prop) (x y : X) :=
      ((∃ i, T i i) ∧ B T x y) ∨ ((¬ ∃ i, T i i) ∧ A T x y)
    ¬ Equivalent (A Q) (B Q) ∧ Equivalent Q (ret Q) ∧
    ∀ R : X → X → Prop,
      ((Equivalent R (A Q) ∨ Equivalent R (B Q)) ↔
        ((∀ x y p z, ContactArea (ContactLevel Q) x y p z ↔ ContactArea (ContactLevel R) x y p z) ∧
         Equivalent R (ret R))) ∧
      ((∀ x y p z, ContactArea (ContactLevel Q) x y p z ↔ ContactArea (ContactLevel R) x y p z) →
        (Concise.ContactInput.datum R ↔ Equivalent R (ret R)))) ∧
    (let C := ContactArea (ContactLevel Q)
    let B := fun x y p z => ∃ o n, Origin Q o ∧ IntrinsicSum Q x n o ∧
      (((∀ t r, C n y t r ↔ Origin Q r) ∧ Origin Q z) ∨
       (¬ (∀ t r, C n y t r ↔ Origin Q r) ∧ C n y z p))
    (∃ i U V, rax_solution Q i U V ∧ DistinctAxis Q i) ∧
    ∀ i U V, rax_solution Q i U V ↔
      (∀ p z, B i i p z ↔ Origin Q z) ∧
      (∀ x y a, U x y a ↔ C x y i a) ∧ (∀ x y a, V x y a ↔ B x y i a)) ∧
    (∀ Z, Z ↔ hs_member K L Z)) := by
  constructor
  · intro h
    obtain ⟨e,K,L,s,_⟩ := hs_exact_criterion.mp h
    exact ⟨e,K,L,s,(hs_member_rule s _).mp
      ⟨bare_datum h,bare_recovery h,bare_tables h,hs_member_rule s⟩⟩
  rintro ⟨e,K,L,_,stored⟩
  exact hs_exact_criterion.mpr (hs_member_read stored).2.2.1.1

/-- Construct a closed instance. The concrete model enters only
    here, after the uniform reconstruction and comparison proofs. -/
theorem bare_exists :
    ∃ (X : Type) (Q : X → X → Prop), Concise.ContactInput.datum Q ∧
    ∃ (e : X) (K L : X → X → X → Prop),
    rax_solution Q e K L ∧ hs_member K L (
    (∃ e o, Origin Q o ∧ DistinctAxis Q e ∧ ContactLevel Q e e ∧
    (∀ x y p, ∃ a, ∀ z, ContactArea (ContactLevel Q) x y p z ↔ Contact.Row Q z a) ∧
    (∀ x y p z, ContactArea (ContactLevel Q) x y p z ↔ ∀ u v k l i j, ContactColumn (ContactLevel Q) x y u i → ContactColumn (ContactLevel Q) x y v j →
      ∃ t, ContactMinor (ContactLevel Q) u v k l z t ∧ ContactMinor (ContactLevel Q) i j k l p t) ∧
    (∀ x y, ∃ r c, ap_value Q e o x y r ∧ ac_shift Q e o r c) ∧
    ∀ x y r c, ap_value Q e o x y r → ac_shift Q e o r c →
      ∀ p z, ContactArea (ContactLevel Q) x y p z ↔ am_mul Q e o c p z) ∧
    (let A (T : X → X → Prop) (x y : X) :=
      ∀ p q z, ContactArea (ContactLevel T) x y p z ↔ ContactArea (ContactLevel T) x y q z
    let B (T : X → X → Prop) (x y : X) :=
      ∃ b n, Origin (A T) b ∧ IntrinsicSum (A T) y n b ∧ A T x n
    let ret (T : X → X → Prop) (x y : X) :=
      ((∃ i, T i i) ∧ B T x y) ∨ ((¬ ∃ i, T i i) ∧ A T x y)
    ¬ Equivalent (A Q) (B Q) ∧ Equivalent Q (ret Q) ∧
    ∀ R : X → X → Prop,
      ((Equivalent R (A Q) ∨ Equivalent R (B Q)) ↔
        ((∀ x y p z, ContactArea (ContactLevel Q) x y p z ↔ ContactArea (ContactLevel R) x y p z) ∧
         Equivalent R (ret R))) ∧
      ((∀ x y p z, ContactArea (ContactLevel Q) x y p z ↔ ContactArea (ContactLevel R) x y p z) →
        (Concise.ContactInput.datum R ↔ Equivalent R (ret R)))) ∧
    (let C := ContactArea (ContactLevel Q)
    let B := fun x y p z => ∃ o n, Origin Q o ∧ IntrinsicSum Q x n o ∧
      (((∀ t r, C n y t r ↔ Origin Q r) ∧ Origin Q z) ∨
       (¬ (∀ t r, C n y t r ↔ Origin Q r) ∧ C n y z p))
    (∃ i U V, rax_solution Q i U V ∧ DistinctAxis Q i) ∧
    ∀ i U V, rax_solution Q i U V ↔
      (∀ p z, B i i p z ↔ Origin Q z) ∧
      (∀ x y a, U x y a ↔ C x y i a) ∧ (∀ x y a, V x y a ↔ B x y i a)) ∧
    (∀ Z, Z ↔ hs_member K L Z)) := by
  obtain ⟨X,Q,h⟩ := hs_direct_datum
  exact ⟨X,Q,h,bare_record.mp h⟩

#print axioms bare_record
#print axioms bare_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
