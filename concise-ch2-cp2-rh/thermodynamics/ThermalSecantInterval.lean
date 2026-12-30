import ThermalIncrementBracket
import ThermalSecantExists
import ThermalDensityOrder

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

/-- Each interval, evaluated exactly on the recovered axes,
    has a weight strictly between its two endpoint predictions. -/
theorem thermal_secant_interval (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (row : ShellRow Q e o K L x h t d c j) (last : ShellRow Q e o K L z H T E C J)
    (read : hs_read Q e o true e x e o q t) (endpt : hs_read Q e o true e z e o p T)
    (lt : ro_less Q e o h H) (qv : IntrinsicSum Q q v p)
    (weight : ShellWeight Q e o K L Y B h d j H g) (va : am_mul Q e o v a g)
    (hj : am_mul Q e o h j R) (HJ : am_mul Q e o H J S) :
    ro_less Q e o R a ∧ ro_less Q e o a S := by
  obtain ⟨y,k,V,D',b,i,A,F,m,n,step,hk,loss,da,jf,mn⟩ := weight
  obtain ⟨u',probe⟩ := step.2.1
  obtain ⟨ek,pv,hv,high⟩ := thermal_secant_width w row last step read endpt probe hk qv lt
  obtain ⟨pA,qF,Fi,l,Z,_,_,ku,bi,li,AZ⟩ :=
    thermal_increment_cell w k' l' two three eu sy rb step probe ek loss
  have Hv := high l ku
  obtain ⟨_,_,_,_,_,_,joined,hk',_,_,_,⟨U,W,di,bj,uw⟩,_⟩ := thermal_join w k' l' row step
  obtain ⟨_,_,_,same,_⟩ := thermal_density_same w k' l' joined last
    (am_congr w hk' hk am_refl am_refl)
  have uw' := (ag_rows w am_refl am_refl same).mp uw
  obtain ⟨pd,nj,_⟩ := thermal_density_facts w k' l' row read hj
  obtain ⟨X₁,jq,_⟩ := am_total w (ad_axis w jf) u'
  obtain ⟨X₂,lJ,_⟩ := am_total w (ad_axis w li) J
  obtain ⟨lg,gu⟩ := thermal_increment_bracket w pd nj pA qF Fi AZ li bi di bj uw' da jf mn jq lJ
  have vR := thermal_secant_scale w hv hj
    (aq_comm w jq (am_closed w hv (ad_axis w va))) pv
  have vS := thermal_secant_scale w Hv HJ lJ pv
  exact ⟨(ro_dilate w pv vR va).mpr lg,(ro_dilate w pv va vS).mpr gu⟩

#print axioms thermal_secant_interval
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
