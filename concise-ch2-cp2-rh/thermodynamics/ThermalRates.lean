import ThermalWidthTest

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

/-- The count is itself one representative of the width at the unit. -/
theorem thermal_width_count (w : rw_marked Q e o f M D P)
    (cn : rc_count Q e o n) : WidthUnits Q e o e n n := by
  refine rc_induct cn (fun j => WidthUnits Q e o e j j) ?_ ?_
  · exact fun j jo _ base _ => base j j jo jo
  exact fun j k cj ih jk F base step =>
    step j k j k e (ih F base step) jk (rpow_unit w cj) jk

/-- The two rates are obtained by reading the width differences at
    the unit. Their separation is exactly the measured width count. -/
theorem thermal_rates (w : rw_marked Q e o f M D P)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o) :
    ∃ r s n j m i k l, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
      IntrinsicSum Q b b n ∧ IntrinsicSum Q n n j ∧ IntrinsicSum Q j n m ∧
      am_mul Q e o s a i ∧ am_mul Q e o s n m ∧
      WidthUnits Q e o e n n ∧ ro_positive Q e o n ∧
      WidthLoss Q e o e i m k ∧ WidthLoss Q e o e i j l ∧
      (∀ z, WidthUnits Q e o e n z → SameRow Q z n) ∧
      (∀ z, WidthLoss Q e o e i m z ↔ SameRow Q z k) ∧
      (∀ z, WidthLoss Q e o e i j z ↔ SameRow Q z l) ∧
      IntrinsicSum Q m k i ∧ IntrinsicSum Q j l i ∧ IntrinsicSum Q k n l ∧
      (ro_positive Q e o k ↔ ro_less Q e o n a) ∧ (SameRow Q k o ↔ SameRow Q a n) := by
  obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨s,three⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨n,bb⟩ := (an_group w).reversible.toProbeSum.total b b
  obtain ⟨j,nn⟩ := (an_group w).reversible.toProbeSum.total n n
  obtain ⟨m,jn⟩ := (an_group w).reversible.toProbeSum.total j n
  have cr := rc_succ (count_one w) two
  have cs := rc_succ cr three
  have cn := count_add w cb cb bb
  have cj := count_add w cn cn nn
  have cm := count_add w cj cn jn
  have ps := ro_rise w (roc_nonnegative w cr) (ro_unit w) three
  have pn := ro_rise w (roc_nonnegative w cb) ⟨roc_nonnegative w cb,nb⟩ bb
  obtain ⟨i,sa,_⟩ := am_total w (am_star_axis w (rc_self w cs)) a
  have ci := count_mul w cs ca sa
  obtain ⟨p,rn,_⟩ := am_total w (am_star_axis w (rc_self w cr)) n
  have rj := am_move w rn am_refl am_refl ((an_group w).single
    (ad_right w (an_group w) two am_one_left am_one_left rn) nn)
  obtain ⟨t,sn,_⟩ := am_total w (ad_axis w sa) n
  have sm := am_move w sn am_refl am_refl ((an_group w).single
    (ad_right w (an_group w) three rj am_one_left sn) jn)
  obtain ⟨k,wk,onlyK,mk⟩ := thermal_loss_unit w ci cm
  obtain ⟨l,wl,onlyL,jl⟩ := thermal_loss_unit w ci cj
  obtain ⟨v,nk⟩ := (an_group w).reversible.toProbeSum.total n k
  have kn := (ag_rows w am_refl am_refl ((an_group w).cancel
    (az_rotate w jn nk mk) jl am_refl)).mp (an_swap w nk)
  refine ⟨r,s,n,j,m,i,k,l,two,three,bb,nn,jn,sa,sm,thermal_width_count w cn,pn,wk,wl,
    fun _ h => thermal_width_at_unit w am_refl h,onlyK,onlyL,mk,jl,kn,?_,?_⟩
  · refine Iff.trans ?_ (ro_dilate w ps sm sa).symm
    constructor
    · exact fun pk => ⟨k,pk,mk⟩
    rintro ⟨z,pz,mz⟩
    exact ro_pos_transfer w pz ((an_group w).cancel mz mk am_refl)
  · constructor
    · exact fun ko => (am_cancel w ps.2 sa sm).mpr (am_rev ((rc_add_zero w ko).mp mk))
    intro eq
    have mo : IntrinsicSum Q m o i := (rc_add_zero w am_refl).mpr
      ((am_cancel w ps.2 sm sa).mp (am_rev eq))
    exact (an_group w).cancel mk mo am_refl

#print axioms thermal_width_count
#print axioms thermal_rates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
