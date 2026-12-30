import OPCapFold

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

/-- Multiplication by a count whose successor vanishes at
    the modulus exchanges the two signs of the unit. -/
theorem op_cap_return_flip (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e a) (ma : CountDvd Q e o m a)
    (hy : rc_count Q e o y) (xy : am_mul Q e o x y z) :
    (CongruentCount Q e o m y e → ∃ b, IntrinsicSum Q z e b ∧ CountDvd Q e o m b) ∧
    ((∃ b, IntrinsicSum Q y e b ∧ CountDvd Q e o m b) → CongruentCount Q e o m z e) := by
  constructor
  · intro ye
    obtain ⟨b,ze⟩ := (an_group w).reversible.toProbeSum.total z e
    have zx := residue_mul_right w hm nm ye hx (aq_comm w xy (cd_axis w hy)) am_one_left
    have ba := residue_add_right w hm nm zx (count_one w) ze xe
    exact ⟨b,ze,residue_dvd_transport w hm (residue_symm ba) ma⟩
  rintro ⟨b,ye,mb⟩
  have hb := rc_succ hy ye
  obtain ⟨t,_,xb⟩ := cd_mul w hx hb
  have zx := ag_distrib w ye xy (am_one_right w (cd_axis w hx)) xb
  obtain ⟨v,te⟩ := (an_group w).reversible.toProbeSum.total t e
  have za := az_rotate w zx xe te
  obtain ⟨i,hi,mi⟩ := ma
  obtain ⟨j,hj,mj⟩ := cd_trans w mb ⟨x,hx,aq_comm w xb (cd_axis w hb)⟩
  exact residue_trans w hm (residue_add_multiple w (count_mul w hx hy xy) hm nm hi mi za)
    (residue_symm (residue_add_multiple w (count_one w) hm nm hj mj (an_swap w te)))

/-- Consecutive powers have opposite signs, including the
    initial pair at exponents zero and one. -/
theorem op_cap_return_sign (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e a) (ma : CountDvd Q e o m a)
    (pow : rpow_at Q e o x k y) (xy : am_mul Q e o x y z) :
    (CongruentCount Q e o m y e ∧ (∃ b, IntrinsicSum Q z e b ∧ CountDvd Q e o m b)) ∨
    ((∃ b, IntrinsicSum Q y e b ∧ CountDvd Q e o m b) ∧ CongruentCount Q e o m z e) := by
  have sign : CongruentCount Q e o m y e ∨
      ∃ b, IntrinsicSum Q y e b ∧ CountDvd Q e o m b := by
    refine rpow_induct pow (fun _ v => CongruentCount Q e o m v e ∨
      ∃ b, IntrinsicSum Q v e b ∧ CountDvd Q e o m b) ?_ ?_
    · intro _ _ _ ve
      exact .inl (residue_of_row w hm nm (count_move w (count_one w) (am_rev ve)) ve)
    intro _ _ v t xv ih _ vt
    have step := op_cap_return_flip w hm nm hx xe ma (op_period_power_count w hx xv) vt
    exact ih.elim (fun ve => .inr (step.1 ve)) (fun neg => .inl (step.2 neg))
  have step := op_cap_return_flip w hm nm hx xe ma (op_period_power_count w hx pow) xy
  exact sign.elim (fun ye => .inl ⟨ye,step.1 ye⟩) (fun neg => .inr ⟨neg,step.2 neg⟩)

#print axioms op_cap_return_flip
#print axioms op_cap_return_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
