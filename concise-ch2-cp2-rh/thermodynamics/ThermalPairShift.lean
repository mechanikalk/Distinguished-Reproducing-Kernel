import ThermalCellReturn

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

/-- Halve the second sixth root v. The two shifts A=1−v/2 and C=A*
    satisfy C=vA. Their product is three times the squared radius of v/2. -/
theorem thermal_pair_shift (w : rw_marked Q e o f M D P) :
    ∃ p a t A C m v n, Aligned Q e p ∧ ap_value Q e o p p a ∧
      IntrinsicSum Q a a t ∧ IntrinsicSum Q t t e ∧ IntrinsicSum Q t a m ∧
      ro_positive Q e o m ∧ IntrinsicSum Q A p e ∧ am_star Q e o A C ∧
      am_mul Q e o A C m ∧ am_mul Q e o v A C ∧
      IntrinsicSum Q e n o ∧ hs_cube Q e o v n := by
  have g := an_group w
  obtain ⟨u,v,pair⟩ := sixth_pair w
  obtain ⟨n,neg⟩ := g.reversible.onto e o
  have cv := sixth_cube w (sixth_reverse w pair) neg
  have vu := (sixth_reverse w pair).2.2
  have nv : ¬ SameRow Q v o := fun z => am_one_live w ((am_zero w vu).mpr (.inl z))
  obtain ⟨_,vs,prod⟩ := sixth_norm w (z := v) ⟨n,cv,sign_unit w neg⟩
  have sv := am_star_move w vs am_refl ((am_cancel w nv prod vu).mpr am_refl)
  have ru := ad_axis w pair.2.2
  have rv := pair.1
  obtain ⟨_,rd,two,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨p,pd⟩ := ap_divide w rd rv (ri_two_live w two)
  have rp := ad_axis w pd
  have pp := (ri_double w two).mp (aq_comm w pd rd)
  obtain ⟨r,rr,pr,_⟩ := am_star_total w rp
  obtain ⟨_,rs⟩ := g.reversible.toProbeSum.total r r
  have rr' := (ag_rows w am_refl am_refl
    (am_star_congr w (ap_star_add w pr pr pp rs) sv am_refl)).mp rs
  obtain ⟨t,pt⟩ := g.reversible.toProbeSum.total p r
  have tt := raq_medial w pp rr' pt pt (an_swap w pair.2.1)
  obtain ⟨a,pa,_⟩ := am_total w rp r
  have diag := hs_pair_product w (am_star_rev w pr) pa
  obtain ⟨_,pu,_⟩ := am_total w rp u
  have aa := (ag_rows w am_refl am_refl (ri_half_unique w
    (ad_right w g pp pu pu vu) tt am_refl)).mp (ag_distrib w rr' pa pa pu)
  obtain ⟨A,rA,up,_⟩ := ah_sum w ru rp
  obtain ⟨C,rC,vr,_⟩ := ah_sum w rv rr
  have Ap := thermal_regroup w up pp pair.2.1
  have rC' := az_rotate w rr' (an_swap w vr) pair.2.1
  have ac := ap_star_add w (am_star_rev w sv) pr up vr
  obtain ⟨U,ue⟩ := g.reversible.toProbeSum.total u e
  obtain ⟨_,ve⟩ := g.reversible.toProbeSum.total v e
  have AA := thermal_regroup w up (an_swap w Ap) ue
  have CC := thermal_regroup w vr rC' ve
  obtain ⟨_,vA,_⟩ := am_total w rv A
  obtain ⟨_,vU,_⟩ := am_total w rv U
  have doubled := ag_distrib w AA vA vA vU
  have unit := ag_distrib w ue vu (am_one_right w rv) vU
  have scaled := am_move w vA am_refl am_refl
    (ri_half_unique w doubled CC (g.single (an_swap w unit) ve))
  obtain ⟨m,ta⟩ := g.reversible.toProbeSum.total t a
  obtain ⟨j,pC,_⟩ := am_total w rp C
  obtain ⟨_,AC,_⟩ := am_total w rA C
  have Aj := ad_right w g Ap AC pC am_one_left
  have aj := ag_distrib w rC' pa pC (am_one_right w rp)
  have tp := an_swap w (az_rotate w pp pt vr)
  have mj := thermal_regroup w ta aj tp
  have norm := am_move w AC am_refl am_refl
    (g.cancel (an_swap w Aj) (an_swap w mj) am_refl)
  have np : ¬ SameRow Q p o := by
    intro z
    exact nv (am_trans (am_rev ((rc_add_zero w z).mp pp)) z)
  have pos : ro_positive Q e o a := ⟨ro_diag w diag,fun z => np ((ah_anisotropic w diag).mp z)⟩
  exact ⟨p,a,t,A,C,m,v,n,rp,diag,aa,tt,ta,
    ro_rise w (ro_add w pos.1 pos.1 aa) pos ta,Ap,ac,norm,scaled,neg,cv⟩

#print axioms thermal_pair_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
