import ThermalChannelRecover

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

/-- Recover a pair of constants from the two composition orders.
    Both orders use the very same output of the product. No interval
    comparison is needed here. -/
theorem thermal_reports_from (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {T : X → X → X → X → Prop}
    (cover : ChannelCoverage Q e o K L a b T)
    (law : ChannelComposition Q e o K L a b T)
    (live : MeasuredChannels Q e o K L a b R S)
    (re : ro_less Q e o R e) (se : ro_less Q e o S e) :
    ∃ Y B, ReportsFrom Q e o K L a b Y B T := by
  obtain ⟨d,pd,rd⟩ := re
  obtain ⟨g,pg,sg⟩ := se
  obtain ⟨I,F,report⟩ := cover R S live
  obtain ⟨Y,dy⟩ := divide_vector w (am_star_axis w (ro_self w pd.1)) pd.2 I
  obtain ⟨B,gb⟩ := divide_vector w (am_star_axis w (ro_self w pg.1)) pg.2 F
  refine ⟨Y,B,?_⟩
  intro r s step i f' pair
  have first := live
  have second := step
  obtain ⟨_,_,_,_,one⟩ := first
  obtain ⟨_,_,_,_,two⟩ := second
  obtain ⟨_,_,_,x,y,q,t,u,V,_,_,_,_,_,_,_,prod,rr,ss,_⟩ :=
    thermal_mixed_step w k' l' one two
  have joint : MeasuredChannels Q e o K L a b t u := ⟨x,y,q,V,prod⟩
  obtain ⟨J,h,last⟩ := cover t u joint
  obtain ⟨ar,as'⟩ := thermal_channel_axis w step
  obtain ⟨j,l,rj,sl,ij,fl⟩ :=
    law R S r s t u live step joint rr ss I F i f' J h report pair last
  obtain ⟨k,m,rk,sm,ik,fm⟩ := law r s R S t u step live joint
    (aq_comm w rr ar) (aq_comm w ss as') i f' I F J h pair report last
  exact ⟨thermal_channel_recover w rd pd.2 dy rj rk ij ik,
    thermal_channel_recover w sg pg.2 gb sl sm fl fm⟩

/-- Supply the reference from the measured family itself. -/
theorem thermal_composition_totals (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {T : X → X → X → X → Prop}
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bb : IntrinsicSum Q b b n) (low : ro_less Q e o n a)
    (cover : ChannelCoverage Q e o K L a b T)
    (law : ChannelComposition Q e o K L a b T) :
    ∃ Y B, ReportsFrom Q e o K L a b Y B T := by
  obtain ⟨t,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  have pe := ro_unit w
  obtain ⟨p,pp,tp,_⟩ := thermal_divide w (ro_rise w pe.1 pe ee) pe
  have lt : ro_less Q e o p e := ⟨p,pp,ad_right w (an_group w) ee am_one_left am_one_left tp⟩
  obtain ⟨x,y,q,R,S,V,_,_,_,_,_,_,_,_,_,step,_,_,_,_,_,_,_,_,_,_,_,sr,re⟩ :=
    thermal_near_step w k' l' ca cb nb bb low pp lt
  exact thermal_reports_from w k' l' cover law ⟨x,y,q,V,step⟩ re (ro_trans w sr re)

#print axioms thermal_reports_from
#print axioms thermal_composition_totals
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
