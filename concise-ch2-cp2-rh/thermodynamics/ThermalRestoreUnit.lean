import ThermalChangeParts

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

/-- Put back one factor C = T/S on a measured diagonal F.
    The new endpoints satisfy Tq' = h + Sq and Sr' = h + Tr.
    The proof reads the actual product shell, including its spread. -/
theorem thermal_restore_unit (w : rw_marked Q e o f M D P)
    (sh : IntrinsicSum Q S h T) (sc : am_mul Q e o S C T)
    (factor : ∃ x, hs_pair Q e o true e x e x C)
    (cell : RadialCell Q e o F a b) :
    ∃ G q r l u p v, am_mul Q e o C F G ∧ RadialCell Q e o G q r ∧
      am_mul Q e o S a l ∧ am_mul Q e o T b u ∧ am_mul Q e o T q p ∧
      am_mul Q e o S r v ∧ IntrinsicSum Q h l p ∧ IntrinsicSum Q h u v := by
  obtain ⟨x,cx⟩ := factor
  obtain ⟨eb,_,t,ft,at'⟩ := (thermal_cell_iff w).mp cell
  have pf := (thermal_cell_read w cell).1
  obtain ⟨y,_,fy,_⟩ := cell
  obtain ⟨G,cf,_⟩ := am_total w (am_star_axis w (ro_self w (compact_positive w cx).1)) F
  obtain ⟨q,r,prod⟩ := thermal_cell_exists w (thermal_realize w cx fy cf)
  obtain ⟨er,_,z,gz,qz⟩ := (thermal_cell_iff w).mp prod
  have ac := ad_axis w cf
  have as' := ad_axis w sc
  have atx := am_closed w sc ac
  obtain ⟨m,cz,_⟩ := am_total w ac z
  have fm := thermal_reassociate w (aq_comm w cf (ad_axis w ft)) cz gz
  have ct := am_move w cz am_refl am_refl ((am_cancel w pf.2 fm ft).mpr am_refl)
  obtain ⟨n,tz,_⟩ := am_total w atx z
  have st := thermal_reassociate w sc ct tz
  obtain ⟨l,sa,_⟩ := am_total w as' a
  obtain ⟨u,tb,_⟩ := am_total w atx b
  obtain ⟨p,tq,_⟩ := am_total w atx q
  obtain ⟨v,sr,_⟩ := am_total w as' r
  obtain ⟨i,sg,_⟩ := am_total w as' G
  have ln := ag_distrib w at' sa st (am_one_right w as')
  have pn := ag_distrib w qz tq tz (am_one_right w atx)
  have sv := ag_distrib w er (am_one_right w as') sr sg
  have tu := ag_distrib w eb (am_one_right w atx) tb (am_compose w sc cf sg)
  exact ⟨G,q,r,l,u,p,v,cf,prod,sa,tb,tq,sr,az_difference w sh (an_swap w pn) (an_swap w ln),
    an_swap w (az_difference w tu sv sh)⟩

#print axioms thermal_restore_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
