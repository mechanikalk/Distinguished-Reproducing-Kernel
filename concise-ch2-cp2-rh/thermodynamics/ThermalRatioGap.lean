import ThermalIntervalFamily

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

/-- Non-strict order from a strict comparison. -/
theorem thermal_weak (xy : ro_less Q e o x y) : RadialLe Q e o x y := by
  obtain ⟨d,pd,xd⟩ := xy
  exact ⟨d,pd.1,xd⟩

/-- Add two strict comparisons. -/
theorem thermal_add_lt (w : rw_marked Q e o f M D P)
    (xy : ro_less Q e o x y) (ab : ro_less Q e o a b)
    (xa : IntrinsicSum Q x a c) (yb : IntrinsicSum Q y b d) : ro_less Q e o c d := by
  obtain ⟨m,ya⟩ := (an_group w).reversible.toProbeSum.total y a
  exact ro_trans w ((thermal_translate w (an_swap w xa) (an_swap w ya)).mp xy)
    ((thermal_translate w ya yb).mp ab)

/-- The crossover for testing a ratio r is p=(1+2r)/(2+r).
    The same gap d satisfies r+d=p and rp+2d=1. -/
theorem thermal_ratio_gap (w : rw_marked Q e o f M D P)
    (pr : ro_positive Q e o r) (re : ro_less Q e o r e) :
    ∃ p d g i, ro_positive Q e o p ∧ ro_less Q e o p e ∧ ro_positive Q e o d ∧
      IntrinsicSum Q r d p ∧ am_mul Q e o r p i ∧ IntrinsicSum Q d d g ∧
      IntrinsicSum Q i g e := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,ee⟩ := add e e
  obtain ⟨b,rr⟩ := add r r
  obtain ⟨t,ra⟩ := add r a
  obtain ⟨s,eb⟩ := add e b
  obtain ⟨l,er⟩ := add e r
  have pe := ro_unit w
  have pa := ro_rise w pe.1 pe ee
  have pt := ro_rise w pr.1 pa ra
  have ps := ro_rise w pe.1 (ro_rise w pr.1 pr rr) eb
  have st := (thermal_translate w (thermal_regroup w er rr eb)
    (thermal_regroup w (an_swap w er) ee ra)).mp re
  obtain ⟨p,pp,tp,_⟩ := thermal_divide w pt ps
  have lt := (ro_dilate w pt tp (am_one_right w (ad_axis w tp))).mpr st
  have ar' := am_star_axis w (ro_self w pr.1)
  obtain ⟨i,rp,_⟩ := am_total w ar' p
  have ir := (ro_dilate w pr rp (am_one_right w ar')).mp lt
  obtain ⟨g,pg,ig⟩ := ro_trans w ir re
  obtain ⟨d,pd,ad,_⟩ := thermal_divide w pa pg
  obtain ⟨m,ap,_⟩ := am_total w (ad_axis w ad) p
  have im := ad_right w (an_group w) ra rp ap tp
  have bg := az_difference w eb im ig
  obtain ⟨v,rv⟩ := add r d
  obtain ⟨u,au,_⟩ := am_total w (ad_axis w ad) v
  obtain ⟨j,aj,_⟩ := am_total w (ad_axis w ad) r
  have ar := am_move w aj am_refl am_refl ((an_group w).single
    (ad_right w (an_group w) ee am_one_left am_one_left aj) rr)
  have vm := (an_group w).single (ag_distrib w rv ar ad au) bg
  have vp := (am_cancel w pa.2 au ap).mpr vm
  exact ⟨p,d,g,i,pp,lt,pd,(ag_rows w am_refl am_refl vp).mp rv,rp,
    ad_right w (an_group w) ee am_one_left am_one_left ad,ig⟩

#print axioms thermal_weak
#print axioms thermal_add_lt
#print axioms thermal_ratio_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
