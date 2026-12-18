import RHContactLawPoint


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

/-- The stronger conclusion covers every direction and every
    pair of inputs, identifies addition and returns the turn. -/
theorem contactlaw_motion (h : (∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) :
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
  unitrow_motion ⟨h.1,contactlaw_extract h.2⟩

/-- Schur factorization on the very same axis as both selected
    graphs, with no external field and no unique naming condition. -/
theorem contactlaw_closure (h : (∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    ∃ o, Origin Q o ∧ hs_member C B (
    ∀ (A₁ A₂ A₃ : X × X × X) d, hp_axes Q e A₁ → hp_axes Q e A₂ → hp_axes Q e A₃ →
    hp_minor Q e o A₁.1 A₁.2.1 A₂.1 A₂.2.1 d → ¬ SameRow Q A₁.1 o → ¬ SameRow Q d o →
    ∃ l b s Z, am_mul Q e o l A₁.1 A₂.1 ∧ am_mul Q e o l A₁.2.1 b ∧
      IntrinsicSum Q b s A₂.2.1 ∧ hp_axes Q e Z ∧ hp_mulVec Q e o A₁ A₂ (o,o,e) Z A₃ ∧
      am_mul Q e o A₁.1 s d ∧
      (∀ x, hp_det Q e o A₁ A₂ A₃ x ↔ am_mul Q e o d Z.2.2 x) ∧
      (∀ W, hp_axes Q e W → hp_mulVec Q e o A₁ A₂ (o,o,e) W A₃ → SameRow Q W.2.2 Z.2.2) ∧
      (¬ SameRow Q A₂.2.1 o → ¬ SameRow Q A₃.2.2 o →
        ∃ i j p q c, am_mul Q e o A₁.1 A₂.2.1 i ∧ am_mul Q e o i A₃.2.2 j ∧
          am_mul Q e o A₂.2.1 p s ∧ am_mul Q e o A₃.2.2 q Z.2.2 ∧ am_mul Q e o p q c ∧
          ¬ SameRow Q j o ∧ (∀ x, hp_det Q e o A₁ A₂ A₃ x ↔ am_mul Q e o j c x) ∧
          ∀ x y, hp_det Q e o A₁ A₂ A₃ x → am_mul Q e o j y x → SameRow Q y c)) := by
  obtain ⟨mark,all⟩ := contactlaw_select h
  refine ⟨mark,?_⟩
  intro e ee add mul S C B
  have sol : rax_solution Q e C B := (all e ee).1.1
  obtain ⟨o,f,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact ⟨sol,o,ra_origin w,(hs_member_rule sol _).mp (contactlaw_factor w)⟩

#print axioms contactlaw_motion
#print axioms contactlaw_closure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
