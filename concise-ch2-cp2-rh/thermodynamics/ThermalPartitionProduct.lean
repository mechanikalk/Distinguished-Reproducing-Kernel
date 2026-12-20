import ThermalMassRadii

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

/-- The same factor C rescales both quadrances. Together with
    the two measured form quotients it transports each squared
    radius and hence their product across arbitrary mode pairs. -/
theorem thermal_partition_product (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (first : ModeGeometry Q e o K L r s T x W p q A G N)
    (other : ModeGeometry Q e o K L r s S y z i j B H R)
    (sc : am_mul Q e o S C T) (cc : am_mul Q e o C C Z)
    (fy : am_mul Q e o X₁ y x) (fz : am_mul Q e o X₂ z W)
    (prod : am_mul Q e o X₁ X₂ F) (zf : am_mul Q e o Z F Y) :
    am_mul Q e o Y H G := by
  obtain ⟨_,_,_,pq,_,_,_,_,_,a,b,g,_,_,rt,ra,sb,_,_,xa,_,_,wb⟩ := thermal_geometry_read w first
  obtain ⟨_,_,_,ij,_,_,_,_,_,a',b',g',_,_,rs,ra',sb',_,_,ya',_,_,zb'⟩ := thermal_geometry_read w other
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ns := (ro_rise w pr.1 (ro_unit w) three).2
  have rc := ad_axis w cc
  have ac := am_compose w rs sc rt
  have gc := am_compose w ra' ac ra
  obtain ⟨u,cb,_⟩ := am_total w rc b'
  have su := raq_cross w cb sb' (aq_comm w gc rc)
  have eq := (am_cancel w ns su sb).mpr am_refl
  have cb' := am_move w cb am_refl am_refl eq
  obtain ⟨D₁,cd₁,_⟩ := am_total w rc X₁
  obtain ⟨D₂,cd₂,_⟩ := am_total w rc X₂
  have ip := aq_quad w fy (aq_comm w ac rc) (aq_comm w cd₁ (ad_axis w fy)) ya' xa
  have jq := aq_quad w fz cb' (aq_comm w cd₂ (ad_axis w fz)) zb' wb
  have product := aq_quad w cc prod cd₁ cd₂ zf
  exact aq_quad w ip jq product ij pq

/-- The same ratio relates the two calibrated totals, since the
    product of squared radii is six times the measured total. -/
theorem thermal_partition_quotient (w : rw_marked Q e o f M D P)
    (six : ro_positive Q e o g)
    (hot : am_mul Q e o g Z₁ G) (cold : am_mul Q e o g Z₂ H)
    (scale : am_mul Q e o Y H G) : am_mul Q e o Y Z₂ Z₁ := by
  obtain ⟨b,yb,_⟩ := am_total w (ad_axis w scale) Z₂
  have gb := raq_cross w yb cold scale
  exact am_move w yb am_refl am_refl ((am_cancel w six.2 gb hot).mpr am_refl)

#print axioms thermal_partition_product
#print axioms thermal_partition_quotient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
