import ThermalTransportLimits

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Recover the product of the repeated form diagonals from the
    weighted channels themselves. Each shell satisfies H S = R.
    The positive outer S can be cancelled. -/
theorem thermal_interval_join (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (inner : ShellRow Q e o K L i d c g n j) (row : ShellRow Q e o K L y H T E C J)
    (outer : ShellRow Q e o K L z h t a b l)
    (pv : ro_positive Q e o p)
    (ug : am_mul Q e o u g r) (un : am_mul Q e o u n s)
    (ve : am_mul Q e o v E R) (vc : am_mul Q e o v C S)
    (pa : am_mul Q e o p a A) (pb : am_mul Q e o p b B)
    (rr : am_mul Q e o r R A) (ss : am_mul Q e o s S B) : am_mul Q e o d H h := by
  obtain ⟨_,_,dg,_⟩ := thermal_coefficients w k' l' inner
  obtain ⟨_,_,hc,_⟩ := thermal_coefficients w k' l' row
  obtain ⟨_,hb,ha,_⟩ := thermal_coefficients w k' l' outer
  obtain ⟨m,dh,_⟩ := am_total w (ad_axis w dg) H
  have ma := aq_quad w (raq_cross w un dg ug) (raq_cross w vc hc ve) dh ss rr
  have ph := compact_positive w outer.1
  have ps := ro_times w pv (ro_times w ph ph hb) pb
  have rb := am_star_axis w (ro_self w ps.1)
  have eq := (am_cancel w ps.2 (aq_comm w ma rb) (aq_comm w (raq_cross w pb ha pa) rb)).mpr am_refl
  exact am_move w dh am_refl am_refl eq

#print axioms thermal_interval_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
