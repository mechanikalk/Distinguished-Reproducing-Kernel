import ThermalNearPower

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

/-- Choose one observed point at which both the amplitude power
    and its square exceed the requested scalar. The two channel
    inequalities follow on the same step from the count comparison. -/
theorem thermal_near_step (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bb : IntrinsicSum Q b b n) (low : ro_less Q e o n a)
    (pp : ro_positive Q e o p) (pe : ro_less Q e o p e) :
    ∃ x y q R S V H T E C J P₀ v z, ¬ SameRow Q x o ∧
      WeightedStep Q e o K L a b x y q R S V ∧ ShellRow Q e o K L y H T E C J ∧
      Amplitude Q e o K x o P₀ ∧ rpow_at Q e o P₀ a v ∧ am_mul Q e o v v z ∧
      am_mul Q e o v E R ∧ am_mul Q e o v C S ∧
      ro_positive Q e o v ∧ ro_less Q e o p z ∧ ro_less Q e o p v ∧
      ro_less Q e o e H ∧ ro_positive Q e o S ∧ ro_less Q e o S R ∧ ro_less Q e o R e := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,two⟩ := add e e
  obtain ⟨s,three⟩ := add r e
  have one := ro_unit w
  have ps := ro_rise w (ro_rise w one.1 one two).1 one three
  have cs := rc_succ (rc_succ (count_one w) two) three
  obtain ⟨i,sa,_⟩ := am_total w (am_star_axis w (ro_self w ps.1)) a
  have pb : ro_positive Q e o b := ⟨roc_nonnegative w cb,nb⟩
  have apos := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_rise w pb.1 pb bb)) low)
  obtain ⟨u,z,pu,ue,uz,pz⟩ :=
    thermal_near_power w (count_mul w cs ca sa) (ro_times w ps apos sa) pp pe
  obtain ⟨x,h,hx,uh,nx⟩ := thermal_near_point w pu ue
  obtain ⟨y,q,R,S,V,step⟩ := thermal_step_exists w k' l' ca cb x
  have copy := step
  obtain ⟨h',_,d,c,_,H,T,E,C,J,P₀,_,v,rx,ry,px,_,_,hb,_,db,_,_,pa,ve,vc,_⟩ := copy
  have uh' := am_move w uh am_refl (hs_unique w hx rx.1) am_refl
  have eh := (ro_dilate w pu (am_one_right w (ad_axis w uh')) uh').mpr ue
  have high := rpow_above w eh hb nb
  obtain ⟨_,hh,hc,_⟩ := thermal_coefficients w k' l' rx
  obtain ⟨_,HH,_,_⟩ := thermal_coefficients w k' l' ry
  have ph := compact_positive w rx.1
  have pH := compact_positive w ry.1
  have pd := ro_times w ph (ro_times w ph ph hh) hc
  obtain ⟨pP,m,pm,md⟩ := (thermal_amplitude w k' rx.2.2.1).2 _ px
  have pv := rpow_positive w pP pa
  have pS := ro_times w pv (ro_times w pH pH HH) vc
  obtain ⟨j,uu,_⟩ := am_total w (ad_axis w uh') u
  have jc := aq_quad w uh' uh' uu hh am_one_left
  obtain ⟨g,uj,_⟩ := am_total w (ad_axis w uh') j
  have gd := aq_quad w uh' jc uj hc am_one_left
  have gm := (am_cancel w pd.2 (am_reverse w gd) (am_reverse w md)).mpr am_refl
  have um := rpow_succ (rpow_succ (rpow_one w (ad_axis w uu)) two uu) three
    (am_move w uj am_refl am_refl gm)
  obtain ⟨j',_,mj,_⟩ := rpow_total w (ad_axis w md) ca
  have eq := rpow_unique w (thermal_iterate w um mj sa) uz
  have vv := (rpow_product w pm pa pa).mp (rpow_move w mj am_refl am_refl eq)
  have ze := thermal_power_lt w pu ue uz (rpow_unit w (rpow_count uz)) (ro_times w ps apos sa).2
  have zv := (ro_dilate w pv vv (am_one_right w (ad_axis w vv))).mp
    ((thermal_square_lt w pv vv).mpr ze)
  obtain ⟨l,_,dl,_⟩ := rpow_total w db.1 ca
  obtain ⟨k,_,dk,_⟩ := rpow_total w db.1 (count_add w cb cb bb)
  have comp := thermal_square_test w pd pP pm md bb db pa (aq_comm w ve (rpow_axis w db)) dk dl
  have ed := thermal_above w k' nx rx.2.2.1
  exact ⟨x,y,q,R,S,V,H,T,E,C,J,P₀,v,z,nx,step,ry,px,pa,vv,ve,vc,pv,pz,ro_trans w pz zv,
    high,pS,(thermal_step_order w k' l' nb step).2 nx,comp.mpr (rpow_increasing w ed dk dl low)⟩

#print axioms thermal_near_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
