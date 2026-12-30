import QuatFour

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

theorem quat_fixed (w : rw_marked Q e o f M D P) (sx : am_star Q e o x x)
    (sy : am_star Q e o y y) :
    (∃ z, am_star Q e o z z ∧ IntrinsicSum Q x y z) ∧
    (∃ z, am_star Q e o z z ∧ IntrinsicSum Q y z x) ∧
    (∃ z, am_star Q e o z z ∧ am_mul Q e o x y z) ∧
    (¬ SameRow Q x o → ∃ z, am_star Q e o z z ∧ am_mul Q e o x z e ∧ am_mul Q e o z x e) := by
  have rx := am_star_axis w sx
  have ry := am_star_axis w sy
  obtain ⟨p,_,xy,_⟩ := ah_sum w rx ry
  obtain ⟨q,rq,qy,_⟩ := ah_subtract w rx ry
  obtain ⟨t,_,qt,_⟩ := am_star_total w rq
  obtain ⟨l,ty⟩ := (an_group w).reversible.toProbeSum.total t y
  have lx := am_star_congr w (ap_star_add w qt sy qy ty) sx am_refl
  have tq := (an_group w).cancel (an_swap w ty) (an_swap w qy) lx
  obtain ⟨v,xv,_⟩ := am_total w rx y
  refine ⟨⟨p,ap_star_add w sx sy xy xy,xy⟩,
    ⟨q,am_star_move w qt am_refl tq,an_swap w qy⟩,⟨v,ac_star_product w sx sy xv xv,xv⟩,?_⟩
  intro nx
  obtain ⟨u,ru,_,_,xu,ux,_⟩ := am_inverse w rx nx
  exact ⟨u,ro_inv_fixed w sx xu ru,xu,ux⟩

/-- The perpendicular mark represents area. Every scalar turn gives
    coordinates for this same algebra of operators. -/
def QuatResult (Q : X → X → Prop) (e o f : X) : Prop :=
  QuatOperatorLaws Q e o f ∧ QuatOperations Q e o ∧ QuatRingLaws Q e o ∧
  QuatDivision Q e o ∧
  (∀ x y, am_star Q e o x x → am_star Q e o y y →
    (∃ z, am_star Q e o z z ∧ IntrinsicSum Q x y z) ∧
    (∃ z, am_star Q e o z z ∧ IntrinsicSum Q y z x) ∧
    (∃ z, am_star Q e o z z ∧ am_mul Q e o x y z) ∧
    (¬ SameRow Q x o → ∃ z, am_star Q e o z z ∧ am_mul Q e o x z e ∧ am_mul Q e o z x e)) ∧
  (∃ i, Turn Q e o i) ∧ ∀ i, Turn Q e o i →
    QuatCoordinates Q e o i ∧ QuatFourLaws Q e o f i

theorem quat_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o f K L, Origin Q o ∧ rax_solution Q e K L ∧
      QuatResult Q e o f ∧ hs_member K L (QuatResult Q e o f) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have result : QuatResult Q e o f :=
    ⟨quat_operator_laws w,quat_operations w,quat_ring_laws w,quat_division w,
      fun _ _ => quat_fixed w,turn_exists w,fun _ hi =>
        ⟨quat_coordinates w hi,quat_four_laws w hi⟩⟩
  exact ⟨o,f,_,_,ra_origin w,sol,result,(hs_member_rule sol _).mp result⟩

#print axioms quat_fixed
#print axioms QuatResult
#print axioms quat_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
