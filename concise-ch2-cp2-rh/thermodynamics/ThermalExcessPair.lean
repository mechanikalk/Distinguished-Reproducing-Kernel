import ThermalExcessLink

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

/-- Recover both excesses from the measured sum and product.
    In particular N + 2W = 3x, so the two multipliers cannot
    be varied independently. -/
theorem thermal_excess_pair (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k)
    (py : ro_positive Q e o Y) (pb : ro_positive Q e o B)
    (sy : am_mul Q e o s Y p) (rb : am_mul Q e o r B q)
    (zb : IntrinsicSum Q Z B Y) (yb : am_mul Q e o Y B Z)
    (ex : IntrinsicSum Q e p x) (ew : IntrinsicSum Q e q W)
    (xw : IntrinsicSum Q x W E) (prod : am_mul Q e o x W N) :
    ∃ A G H F z j i, IntrinsicSum Q p q A ∧ am_mul Q e o p q G ∧
      IntrinsicSum Q A G H ∧ IntrinsicSum Q r A E ∧ IntrinsicSum Q e H N ∧
      ro_positive Q e o p ∧ ro_positive Q e o q ∧ ro_positive Q e o A ∧
      ro_positive Q e o G ∧ ro_positive Q e o H ∧
      am_mul Q e o r A F ∧ IntrinsicSum Q F H z ∧ am_mul Q e o k p z ∧
      am_mul Q e o r W j ∧ IntrinsicSum Q N j i ∧ am_mul Q e o s x i := by
  obtain ⟨G,j',i',pg,sq,rp,gj⟩ := thermal_excess_product w sy rb zb yb
  obtain ⟨A,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  obtain ⟨H,ag⟩ := (an_group w).reversible.toProbeSum.total A G
  obtain ⟨t,xq,_⟩ := am_total w (ad_axis w prod) q
  have qg := ad_right w (an_group w) ex am_one_left pg xq
  have xt := ag_distrib w ew (am_one_right w (ad_axis w prod)) xq prod
  have en := az_rotate w ex (az_rotate w pq qg ag) xt
  have re := raq_medial w ex ew two pq xw
  obtain ⟨u,v,F,z,rq,sp,hu,ra,fh,kp⟩ :=
    thermal_excess_link w two three five pq sq rp gj ag
  obtain ⟨j,rw,_⟩ := am_total w (ad_axis w rb) W
  obtain ⟨i,sx,_⟩ := am_total w (ad_axis w sy) x
  have rj := ag_distrib w ew (am_one_right w (ad_axis w rb)) rq rw
  have si := ag_distrib w ex (am_one_right w (ad_axis w sy)) sp sx
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pp := ro_times w (ro_rise w pr.1 (ro_unit w) three) py sy
  have pq' := ro_times w pr pb rb
  have pa := ro_rise w pp.1 pq' pq
  have pg' := ro_times w pp pq' pg
  exact ⟨A,G,H,F,z,j,i,pq,pg,ag,re,en,pp,pq',pa,pg',ro_rise w pa.1 pg' ag,ra,fh,kp,
    rw,raq_medial w (an_swap w three) hu en rj si,sx⟩

#print axioms thermal_excess_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
