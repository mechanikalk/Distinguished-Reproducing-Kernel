import HXPower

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
variable {U H V G Y J K Z U₁ H₁ V₁ G₁ U₂ H₂ V₂ G₂ A B R S T N : X}

/-- Both signs together account for one unit after multiplication
    by the repetition count. The unobserved square accounts for the rest. -/
def HXMass (Q : X → X → Prop) (e o a v t s : X) : Prop :=
  am_mul Q e o a v t ∧ ¬ SameRow Q v o ∧ ¬ SameRow Q t o ∧
  ro_positive Q e o s ∧ am_mul Q e o a s e ∧
  (∀ u, am_mul Q e o a u e ↔ SameRow Q u s) ∧
  (∀ d, IntrinsicSum Q a a d → ∀ r, IntrinsicSum Q r r s ↔ am_mul Q e o d r e) ∧
  (∃ g, IntrinsicSum Q s g e ∧ ro_real_square Q e o g) ∧
  ∀ g, IntrinsicSum Q s g e → ∃ b, am_mul Q e o a g b ∧ IntrinsicSum Q b e a ∧
    (SameRow Q g o ↔ SameRow Q a e)

/-- Cancelling the live position is legitimate only after the
    comparison with the squared length of the same returned column. -/
theorem hx_inverse (w : rw_marked Q e o f M D P)
    (av : am_mul Q e o a v t) (ts : am_mul Q e o t s v)
    (nv : ¬ SameRow Q v o) (ps : ro_positive Q e o s) : am_mul Q e o a s e := by
  have rs := am_star_axis w (ro_self w ps.1)
  obtain ⟨_,sa,_⟩ := am_total w rs a
  have unit := ho_cancel w nv (am_compose w sa av (aq_comm w ts rs)) am_one_left
  exact am_move w (aq_comm w sa (ad_axis w av)) am_refl am_refl unit

theorem hx_half (w : rw_marked Q e o f M D P) (ae : am_mul Q e o a s e)
    (aa : IntrinsicSum Q a a d) : IntrinsicSum Q r r s ↔ am_mul Q e o d r e := by
  have ra := ad_axis w ae
  obtain ⟨_,ar,_⟩ := am_total w ra r
  obtain ⟨_,dr,_⟩ := am_total w (an_sum_axis w ra ra aa) r
  constructor
  · intro rr
    exact am_move w dr am_refl am_refl
      ((an_group w).single (ad_right w (an_group w) aa ar ar dr) (ag_distrib w rr ar ar ae))
  intro de
  obtain ⟨b,rr⟩ := (an_group w).reversible.toProbeSum.total r r
  obtain ⟨_,ab,_⟩ := am_total w ra b
  have na : ¬ SameRow Q a o := fun ao => am_one_live w ((am_zero w ae).mpr (.inl ao))
  exact (ag_rows w am_refl am_refl ((am_cancel w na ab ae).mpr
    ((an_group w).single (ag_distrib w rr ar ar ab) (ad_right w (an_group w) aa ar ar de)))).mp rr

theorem hx_residual (w : rw_marked Q e o f M D P)
    (ae : am_mul Q e o a s e) (sg : IntrinsicSum Q s g e) :
    ∃ b, am_mul Q e o a g b ∧ IntrinsicSum Q b e a ∧ (SameRow Q g o ↔ SameRow Q a e) := by
  have ra := ad_axis w ae
  obtain ⟨b,ag,_⟩ := am_total w ra g
  have be := an_swap w (ag_distrib w sg ae ag (am_one_right w ra))
  have na : ¬ SameRow Q a o := fun ao => am_one_live w ((am_zero w ae).mpr (.inl ao))
  refine ⟨b,ag,be,fun go => am_rev ((rc_add_zero w ((am_zero w ag).mpr (.inr go))).mp
    (an_swap w be)),?_⟩
  intro same
  exact ((am_zero w ag).mp (rc_injective w be
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 same)).resolve_left na

#print axioms HXMass
#print axioms hx_inverse
#print axioms hx_half
#print axioms hx_residual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
