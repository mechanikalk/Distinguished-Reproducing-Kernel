import ThermalModeCuts
import ThermalLiftGrid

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

/-- The contact gap is one unit of the new grid. The outer gap
    has exactly m of these units. The two pairs consequently have
    ranks 3 and 2, and 3m and 2m. -/
theorem thermal_four_ranks (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (cm : rc_count Q e o m) (em : IntrinsicSum Q e m h)
    (qt : IntrinsicSum Q q t e) (ht : am_mul Q e o h t e)
    (rq : am_mul Q e o r q i) (sa : am_mul Q e o s a i)
    (rt : am_mul Q e o r t j) (sb : am_mul Q e o s b j) :
    ∃ g u v l n, am_mul Q e o s h g ∧ ro_positive Q e o u ∧ am_mul Q e o g u e ∧
      am_mul Q e o u r b ∧ am_mul Q e o u s t ∧ IntrinsicSum Q b u t ∧
      am_mul Q e o m r l ∧ am_mul Q e o m s n ∧ am_mul Q e o u l a ∧
      am_mul Q e o u n q ∧ am_mul Q e o u m v ∧ IntrinsicSum Q a v q := by
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have ph := ro_rise w (roc_nonnegative w cm) (ro_unit w) (an_swap w em)
  have pt := inverse_positive w ph ht
  obtain ⟨u,pu,su,_⟩ := thermal_divide w ps pt
  obtain ⟨ru,bu⟩ := thermal_channel_gap w three ps rt sb su
  obtain ⟨g,sh,_⟩ := am_total w (ad_axis w su) h
  have hs := aq_comm w sh (ad_axis w ht)
  have gu := am_compose w hs su ht
  obtain ⟨_,tm,_⟩ := am_total w (ad_axis w (am_reverse w ht)) m
  have tq := am_move w tm am_refl am_refl ((an_group w).cancel
    (ag_distrib w em (am_one_right w (ad_axis w tm)) tm (am_reverse w ht)) (an_swap w qt) am_refl)
  obtain ⟨v,um,_⟩ := am_total w (ad_axis w (am_reverse w gu)) m
  have sv := thermal_reassociate w su um tq
  obtain ⟨rv,av⟩ := thermal_channel_gap w three ps rq sa sv
  have rm := am_star_axis w (rc_self w cm)
  obtain ⟨l,mr,_⟩ := am_total w rm r
  obtain ⟨n,ms,_⟩ := am_total w rm s
  have vr := am_closed w um rm
  have ur := aq_comm w ru (ad_axis w um)
  have us := aq_comm w su (ad_axis w um)
  exact ⟨g,u,v,l,n,sh,pu,gu,ur,us,bu,mr,ms,thermal_reassociate w um mr (aq_comm w rv vr),
    thermal_reassociate w um ms (aq_comm w sv vr),um,av⟩

/-- Read the four measured cells with their actual form diagonals.
    Only the given upper and lower pairs of the coupled measurement
    enter the comparison. -/
theorem thermal_four_cells (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (tt : IntrinsicSum Q T T q) (ss : IntrinsicSum Q S S t)
    (qt : IntrinsicSum Q q t e) (pair : CoupledModes Q e o K L r s m p T S F G k l A N U V) :
    ∃ h H y z a b i j n v, RadialCell Q e o h q m ∧ RadialCell Q e o H a n ∧
      RadialCell Q e o y t p ∧ RadialCell Q e o z b v ∧
      IntrinsicSum Q e m h ∧ am_mul Q e o h t e ∧
      am_mul Q e o r q i ∧ am_mul Q e o s a i ∧ am_mul Q e o r t j ∧ am_mul Q e o s b j := by
  obtain ⟨h,H,_,n,_,_,_,y,z,_,v,_,_,_,_,_,_,_,_,_,outer,im,inner,kp,_⟩ := pair
  obtain ⟨a,i,first,second,rq,sa⟩ := thermal_mode_cuts w two outer tt
  obtain ⟨b,j,third,fourth,rt,sb⟩ := thermal_mode_cuts w two inner ss
  obtain ⟨ei,_,_,ht,qt'⟩ := (thermal_cell_iff w).mp first
  obtain ⟨x,tx,hx,xx,read⟩ := first
  obtain ⟨d,td,yd,dd,read'⟩ := third
  exact ⟨h,H,y,z,a,b,i,j,n,v,⟨x,tx,hx,ap_compat w xx am_refl am_refl im,read⟩,
    second,⟨d,td,yd,ap_compat w dd am_refl am_refl kp,read'⟩,fourth,
    (ag_rows w am_refl im am_refl).mp ei,am_move w ht am_refl
      ((an_group w).cancel qt' qt am_refl) am_refl,rq,sa,rt,sb⟩

#print axioms thermal_four_ranks
#print axioms thermal_four_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
