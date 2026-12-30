import ThermalUnweighted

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

/-- Read the two unweighted increments on the same shell. The
    resulting lower and upper equations are 1 + 2F = C and F + 3A = J. -/
theorem thermal_raw_equations (w : rw_marked Q e o f M D P)
    (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (cj : IntrinsicSum Q c j d) (loss : StepLoss Q e o d c Y B A F) :
    ∃ p g, am_mul Q e o r F p ∧ IntrinsicSum Q e p c ∧
      am_mul Q e o s A g ∧ IntrinsicSum Q F g j := by
  obtain ⟨x,y,i,dx,cy,yf,af,xi⟩ := loss
  obtain ⟨p,rf,ep⟩ := thermal_raw_mode w eu rb cy yf
  obtain ⟨q,si,eq⟩ := thermal_raw_mode w eu sy dx xi
  obtain ⟨g,sa,_⟩ := am_total w (ad_axis w sy) A
  obtain ⟨t,sf,_⟩ := am_total w (ad_axis w sy) F
  obtain ⟨h,fg⟩ := (an_group w).reversible.toProbeSum.total F g
  have pf := ad_right w (an_group w) three rf am_one_left sf
  have tg := ag_distrib w (an_swap w af) sf sa si
  have ph := az_rotate w pf fg tg
  have pj := az_difference w cj eq ep
  exact ⟨p,g,rf,ep,sa,(ag_rows w am_refl am_refl
    ((an_group w).cancel ph (an_swap w pj) am_refl)).mp fg⟩

/-- At squared radius t, the two increments satisfy
    2F = t(h+1) and 6A = t²(2h+1), including t = 0. -/
theorem thermal_raw_polynomial (w : rw_marked Q e o f M D P)
    (ph : ro_positive Q e o h) (two : IntrinsicSum Q e e r) (et : IntrinsicSum Q e t h)
    (hh : am_mul Q e o h h c) (hc : am_mul Q e o h c d)
    (cj : IntrinsicSum Q c j d) (rf : am_mul Q e o r F p)
    (ep : IntrinsicSum Q e p c) (fg : IntrinsicSum Q F g j) :
    ∃ b z v W, IntrinsicSum Q h e b ∧ IntrinsicSum Q h b z ∧
      am_mul Q e o b t p ∧ am_mul Q e o t t v ∧
      am_mul Q e o z v W ∧ am_mul Q e o r g W := by
  have rh := ad_axis w hh
  have rt := az_diff_axis w am_unit rh et
  have rc := am_closed w hh rh
  obtain ⟨a,ht,_⟩ := am_total w rh t
  have ha := ag_distrib w et (am_one_right w rh) ht hh
  have ta := az_difference w ha ep et
  obtain ⟨b,he⟩ := (an_group w).reversible.toProbeSum.total h e
  obtain ⟨z,hb⟩ := (an_group w).reversible.toProbeSum.total h b
  have pb := ro_rise w ph.1 (ro_unit w) he
  have rb' := am_star_axis w (ro_self w pb.1)
  obtain ⟨q,bt,_⟩ := am_total w rb' t
  have bp := am_move w bt am_refl am_refl ((an_group w).single
    (ad_right w (an_group w) he ht am_one_left bt) ta)
  have rz := am_star_axis w (ro_self w (ro_rise w ph.1 pb hb).1)
  obtain ⟨u,zt,_⟩ := am_total w rz t
  have ap := ad_right w (an_group w) hb ht bp zt
  obtain ⟨v,tt,_⟩ := am_total w rt t
  obtain ⟨W,zv,_⟩ := am_total w rz v
  have ut := am_compose w zt tt zv
  obtain ⟨l,cl,_⟩ := am_total w rc t
  have ct := am_move w cl am_refl am_refl ((an_group w).cancel
    (ag_distrib w et (am_one_right w rc) cl (aq_comm w hc rc)) cj am_refl)
  obtain ⟨x,ax,_⟩ := am_total w (am_closed w ht rt) t
  obtain ⟨y,py,_⟩ := am_total w (am_closed w bp rt) t
  have aj := ad_right w (an_group w) ha ht ax ct
  have tj := ad_right w (an_group w) ep am_one_left py ct
  have xy := ad_right w (an_group w) ap ax py ut
  obtain ⟨m,jj⟩ := (an_group w).reversible.toProbeSum.total j j
  have pw := raq_medial w aj tj ta xy jj
  obtain ⟨i,rg,_⟩ := am_total w (ad_axis w rf) g
  have ff := ad_right w (an_group w) two am_one_left am_one_left rf
  have gg := ad_right w (an_group w) two am_one_left am_one_left rg
  have pi := raq_medial w fg fg ff gg jj
  exact ⟨b,z,v,W,he,hb,bp,tt,zv,am_move w rg am_refl am_refl ((an_group w).cancel pi pw am_refl)⟩

#print axioms thermal_raw_equations
#print axioms thermal_raw_polynomial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
