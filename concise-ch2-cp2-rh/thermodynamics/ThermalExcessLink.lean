import ThermalResponse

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

/-- The product of the two excesses p = 3Y and q = 2B is fixed
    by the same difference that gave the measured total. -/
theorem thermal_excess_product (w : rw_marked Q e o f M D P)
    (sy : am_mul Q e o s Y p) (rb : am_mul Q e o r B q)
    (zb : IntrinsicSum Q Z B Y) (yb : am_mul Q e o Y B Z) :
    ∃ G j i, am_mul Q e o p q G ∧ am_mul Q e o s q j ∧
      am_mul Q e o r p i ∧ IntrinsicSum Q G j i := by
  obtain ⟨k,sr,_⟩ := am_total w (ad_axis w sy) r
  have rk := am_closed w sr (ad_axis w rb)
  obtain ⟨G,kz,_⟩ := am_total w rk Z
  obtain ⟨j,kb,_⟩ := am_total w rk B
  obtain ⟨i,ky,_⟩ := am_total w rk Y
  exact ⟨G,j,i,aq_quad w sr yb sy rb kz,thermal_reassociate w sr rb kb,
    thermal_reassociate w (aq_comm w sr (ad_axis w rb)) sy ky,ag_distrib w zb kz kb ky⟩

/-- The measured modes have one exact linear dependence.
    In scalar notation A = p+q, H = A+pq, H+2q = 3p, 2A+H = 5p. -/
theorem thermal_excess_link (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k)
    (pq : IntrinsicSum Q p q A) (sq : am_mul Q e o s q j) (rp : am_mul Q e o r p i)
    (gj : IntrinsicSum Q G j i) (ah : IntrinsicSum Q A G H) :
    ∃ u v F z, am_mul Q e o r q u ∧ am_mul Q e o s p v ∧
      IntrinsicSum Q H u v ∧ am_mul Q e o r A F ∧
      IntrinsicSum Q F H z ∧ am_mul Q e o k p z := by
  obtain ⟨u,rq,_⟩ := am_total w (ad_axis w rp) q
  obtain ⟨v,sp,_⟩ := am_total w (ad_axis w sq) p
  obtain ⟨F,ra,_⟩ := am_total w (ad_axis w rp) A
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have rk := am_star_axis w (ro_self w (ro_add w pr.1 (ro_rise w pr.1 (ro_unit w) three).1 five))
  obtain ⟨z,kp,_⟩ := am_total w rk p
  obtain ⟨t,gu⟩ := (an_group w).reversible.toProbeSum.total G u
  have uq := ad_right w (an_group w) three rq am_one_left sq
  have ip := ad_right w (an_group w) three rp am_one_left sp
  have qt := an_swap w (thermal_regroup w gu uq gj)
  have hu := thermal_regroup w ah gu (thermal_regroup w pq qt (an_swap w ip))
  have iv := ad_right w (an_group w) five rp sp kp
  exact ⟨u,v,F,z,rq,sp,hu,ra,
    thermal_regroup w (ag_distrib w pq rp rq ra) (an_swap w hu) iv,kp⟩

#print axioms thermal_excess_product
#print axioms thermal_excess_link
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
