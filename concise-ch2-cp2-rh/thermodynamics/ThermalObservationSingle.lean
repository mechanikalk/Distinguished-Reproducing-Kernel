import ThermalSingleAdjacent
import ThermalObservation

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

/-- Fit the inner ratio to the shell with one blank. Its squared
    radius converts the outer ratio to the inner one. -/
theorem thermal_observation_single (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    {E' : X → Prop} (first : RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h) :
    ∃ t c, IntrinsicSum Q S S t ∧ SingleBlank Q e o L E' t ∧
      RadialCell Q e o c t p ∧ am_mul Q e o p T S ∧ ro_positive Q e o T := by
  obtain ⟨_,nm,_,_,_,mp,pt,ps,_⟩ := thermal_observation_read w ee kc lp two three five first
  obtain ⟨run,top,near,⟨_,_,_,_,pair⟩,_⟩ := first
  obtain ⟨⟨a,b,tt,ss,ab⟩,_⟩ := thermal_coupled_complement w two mp pair
  obtain ⟨_,_,_,_,_,_,_,c,_,j,_,_,_,_,_,_,_,_,_,_,_,_,inner,jp,_⟩ := pair
  obtain ⟨_,_,t,u,st,tu,cu,_,cell⟩ := thermal_outer_mode w two three inner ps
  have bt := (an_group w).single ss st
  have ua := (an_group w).cancel tu ((ag_rows w bt am_refl am_refl).mp (an_swap w ab)) am_refl
  have ca := am_move w cu am_refl ua am_refl
  have ct := am_move w (thermal_cell_read w cell).2.2.2.2.1 am_refl am_refl jp
  have rt := an_sum_axis w (am_star_axis w (ro_self w ps.1)) (am_star_axis w (ro_self w ps.1)) st
  have pa := am_compose w (aq_comm w ct rt) ca (am_one_right w rt)
  obtain ⟨_,prod,_⟩ := am_total w (ad_axis w pa) T
  have eq := (am_cancel w (ri_two_live w two)
    (raq_cross w prod (thermal_twice w two tt) pa) (thermal_twice w two st)).mpr am_refl
  have ni : ¬ SameRow Q i o := by
    rcases thermal_retention_cases run with base|⟨_,_,prior,add,_⟩
    · obtain ⟨y,ey,yz⟩ := near.1
      exact ((am_is_zero w).mpr (am_rev ((base.2 y).mpr ey)) z yz).elim
    exact (ro_rise w (roc_nonnegative w (thermal_retention_count prior)) (ro_unit w) add).2
  obtain ⟨_,_,_,_,_,_,_,_,high,nv,_,other,_,one,_⟩ := thermal_blank_stage w ee kc lp two ni run
  have mn := thermal_peak_agreement w (fun _ => Iff.rfl) top high
  have pv := (am_cancel w nm mp (am_move w nv (am_rev mn) am_refl am_refl)).mpr am_refl
  have oneT := (one t).mpr ((thermal_cell_order w cell other).2.mp (am_trans jp pv))
  obtain ⟨ej,nn,v,cv,tv⟩ := (thermal_cell_iff w).mp cell
  have shell := (thermal_cell_iff w).mpr
    ⟨(ag_rows w am_refl jp am_refl).mp ej,ro_diag w near.2.1,v,cv,tv⟩
  exact ⟨t,c,st,oneT,shell,am_move w prod am_refl am_refl eq,pt⟩

#print axioms thermal_observation_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
