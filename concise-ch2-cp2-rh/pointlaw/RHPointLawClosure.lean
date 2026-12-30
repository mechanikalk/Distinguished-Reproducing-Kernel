import RHPointLawSelection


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
/-- The same finite projection test computes addition on arbitrary inputs.
    Recover both cubic graphs by point formulas from either of their faces.
    The normalized input is the face carrying the loop at e. -/
theorem pointlaw_closure (h : (∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    let C := PathCompact Q e
    let B := PathPartner Q e
    rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L →
      (∀ x y z, K x y z ↔ C x y z) ∧ (∀ x y z, L x y z ↔ B x y z)) ∧
    (∀ x y z, PathSum Q e x y z ↔ IntrinsicSum Q x y z) ∧
    (∀ o a x y, Origin Q o → (ThreeProjections Q a o y x ↔ PathSum Q e a x y)) ∧
    (∃ o, Origin Q o ∧ (∀ x y z, PathMul Q e x y z ↔ am_mul Q e o x y z) ∧
      ∀ x y z, PathValue Q e x y z ↔ ap_value Q e o x y z) ∧
    hs_member C B ((∀ x y, Q x y ↔ Links B x y) ∧
      (∀ x y z, C x y z ↔ PathCompact (Links C) e x y z) ∧
      (∀ x y z, B x y z ↔ PathPartner (Links C) e x y z) ∧
      (∀ x y z, C x y z ↔ PathCompact (Links B) e x y z) ∧
      (∀ x y z, B x y z ↔ PathPartner (Links B) e x y z) ∧
      (∀ Z, Z ↔ hs_member C B Z)) := by
  obtain ⟨mark,all⟩ := pointlaw_select h
  refine ⟨mark,?_⟩
  intro e ee C B
  have s := (all e ee).1.1
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have sol := (incidence_equation s).1
  refine ⟨sol,fun K L s' => (incidence_equation s').2.2,fun _ _ _ => incidence_sum w,?_,
    ⟨o,ra_origin w,fun _ _ _ => incidence_mul w,fun _ _ _ => incidence_value w⟩,
    (hs_member_rule sol _).mp ⟨unitrow_readback sol ee,?_⟩⟩
  · intro z a x y blank
    have flip : PairLink Q a z y x ↔ PairLink Q z a x y := ⟨pointlaw_flip,pointlaw_flip⟩
    exact (pointlaw_bounded s ee blank).trans
      (flip.trans ((recenter_sum s ee z a x y blank).trans (incidence_sum w).symm))
  obtain ⟨p,q,r,t⟩ := incidence_repeat s
  exact ⟨p,q,r,t,hs_member_rule sol⟩

#print axioms pointlaw_closure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
