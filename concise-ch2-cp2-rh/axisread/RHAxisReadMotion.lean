import RHAxisReadWitness


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The three original claims, before using any solution. -/
theorem axisread_inputs (h : (∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  unitrow_inputs ⟨h.1,axisread_extract h.2⟩

theorem axisread_point_inputs (h : (∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o x k ∧ ThreeProjections Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u)) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  axisread_inputs ⟨h.1,axisread_points h.2⟩

/-- The displacement is addition. Agreement is preserved and
    reflected for arbitrary inputs. Three further turns give the inverse. -/
theorem axisread_motion (h : (∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    (∃ e, Q e e) ∧
    (∀ e, Q e e → ∃ o f, Origin Q o ∧ Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    (∀ x y, LocalStep Q e f x y ↔ ProjectionLink Q e o e x y) ∧
    (∀ x y, ProjectionLink Q e o e x y ↔ IntrinsicSum Q e x y) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x) ∧
    (∀ o a x y, Origin Q o → (PairLink Q o a x y ↔ IntrinsicSum Q a x y)) ∧
    (∀ x y u, ∃ v, PairLink Q x y u v ∧
      ∀ w, PairLink Q x y u w ↔ Contact.Row Q w v) ∧
    (∀ t x k, PairLink Q t x t k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :=
  unitrow_motion ⟨h.1,axisread_extract h.2⟩

theorem axisread_criterion :
    (∃ e K L, Q e e ∧ rax_solution Q e K L) ↔
    (∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) :=
  unitrow_unmarked.trans (and_congr Iff.rfl axisread_iff.symm)

theorem axisread_previous :
    ((∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ↔
    (∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a :=
  axisread_criterion.symm.trans pointlaw_criterion

#print axioms axisread_inputs
#print axioms axisread_point_inputs
#print axioms axisread_motion
#print axioms axisread_criterion
#print axioms axisread_previous
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
