import ThermalCoupledComplement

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

/-- The doubled mode temperatures add to one. Their product P'
    is the inverse of the first form product F. It determines the
    excess x up to row equality by (3 + 4P')x = 6P'. -/
theorem thermal_excess_temperature (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (six : am_mul Q e o s r g)
    (mp : am_mul Q e o m p e)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V)
    (sf : am_mul Q e o s F z) (zc : IntrinsicSum Q z c l) (lx : am_mul Q e o l x g) :
    ∃ t u P' C' h j, IntrinsicSum Q T T t ∧ IntrinsicSum Q S S u ∧
      IntrinsicSum Q t u e ∧ am_mul Q e o t u P' ∧ am_mul Q e o F P' e ∧
      am_mul Q e o c P' C' ∧ IntrinsicSum Q s C' h ∧ am_mul Q e o g P' j ∧
      am_mul Q e o h x j ∧ ∀ y, am_mul Q e o h y j ↔ SameRow Q y x := by
  obtain ⟨⟨_,_,tt,ss,add⟩,_⟩ := thermal_coupled_complement w two mp pair
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,outer,_,inner,_,xy,_⟩ := pair
  obtain ⟨_,_,_,_,_,px,_,_,_,t,_,_,_,_,rt,_,_,tv,xv,_⟩ := thermal_geometry_read w outer
  obtain ⟨_,_,_,_,_,py,_,_,_,u,_,_,_,_,ru,_,_,uw,yw,_⟩ := thermal_geometry_read w inner
  have eq := am_congr w rt (thermal_twice w two tt) am_refl am_refl
  have eq' := am_congr w ru (thermal_twice w two ss) am_refl am_refl
  have tu := (ag_rows w eq eq' am_refl).mpr add
  have xu := am_move w xv am_refl ((an_group w).cancel tv tu am_refl) am_refl
  have yt := am_move w yw am_refl ((an_group w).cancel uw (an_swap w tu) am_refl) am_refl
  obtain ⟨P',prod,_⟩ := am_total w (ad_axis w (am_reverse w yt)) u
  have fp := aq_quad w yt xu (aq_comm w xy (ad_axis w yt)) prod (am_one_left (x := e))
  have rp := ad_axis w (am_reverse w fp)
  have zp := am_compose w sf fp (am_one_right w (ad_axis w sf))
  obtain ⟨C',cp,_⟩ := am_total w (am_closed w four (ad_axis w four)) P'
  obtain ⟨h,lp,_⟩ := am_total w (ad_axis w lx) P'
  have sh := ad_right w (an_group w) zc zp cp lp
  obtain ⟨j,gp,_⟩ := am_total w (am_closed w six (ad_axis w four)) P'
  have hx := am_compose w (aq_comm w lp rp) lx (aq_comm w gp rp)
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have pp := ro_times w (inverse_positive w py yt) (inverse_positive w px xu) prod
  have ph := ro_rise w ps.1 (ro_times w (ro_times w pr pr four) pp cp) sh
  exact ⟨t,u,P',C',h,j,(ri_double w two).mp rt,(ri_double w two).mp ru,tu,prod,fp,cp,sh,gp,hx,
    fun _ => ⟨fun hy => (am_cancel w ph.2 hy hx).mpr am_refl,
      fun yx => am_move w hx am_refl (am_rev yx) am_refl⟩⟩

#print axioms thermal_excess_temperature
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
