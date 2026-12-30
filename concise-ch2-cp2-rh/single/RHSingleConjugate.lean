import RHSingleParity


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


/-- Multiplication preserves unit norm, including at noncanonical
    names for the factors and their product. -/
theorem single_product (w : rw_marked Q e o f M D P)
    (hx : NormAt Q e o x e) (hy : NormAt Q e o y e)
    (xy : am_mul Q e o x y z) : NormAt Q e o z e := by
  have rz := am_closed w xy (hy.elim (fun _ h => am_star_axis w h.1))
  obtain ⟨j,_,zj,_⟩ := am_star_total w rz
  obtain ⟨s,mul,_⟩ := am_total w rz j
  have se := norm_mul w hx hy xy ⟨j,zj,mul⟩
  exact ⟨j,zj,am_move w mul am_refl am_refl (am_congr w se am_one_left am_refl am_refl)⟩

/-- Conjugating x ↦ z x* by the unit phase r gives x ↦ r(zr) x*.
    The new multiplier has the same unit norm, so its real block
    has the very same two signed minors. -/
theorem single_twist (w : rw_marked Q e o f M D P) :
    ∀ z r, NormAt Q e o z e → NormAt Q e o r e →
      ∃ b c, am_mul Q e o z r b ∧ am_mul Q e o r b c ∧ NormAt Q e o c e ∧
        ∀ t x y a d p v, am_star Q e o r t → am_mul Q e o t x y →
          am_star Q e o y a → am_star Q e o x d → am_mul Q e o z a p →
          am_mul Q e o r p v → am_mul Q e o c d v := by
  intro z r hz hr
  have rz : Aligned Q e z := hz.elim (fun _ h => am_star_axis w h.1)
  have rr : Aligned Q e r := hr.elim (fun _ h => am_star_axis w h.1)
  obtain ⟨b,zb,_⟩ := am_total w rz r
  obtain ⟨c,rc,_⟩ := am_total w rr b
  refine ⟨b,c,zb,rc,single_product w hr (single_product w hz hr zb) rc,?_⟩
  intro t x y a d p v rt tx ya xd za rv
  obtain ⟨h,rh,_⟩ := am_total w rr d
  have ha := am_star_congr w (ac_star_product w (am_star_rev w rt) xd tx rh) ya am_refl
  exact am_compose w rc (am_compose w zb (am_move w rh am_refl am_refl ha) za) rv

#print axioms single_product
#print axioms single_twist
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
