import ThermalProjectionCensus
import ThermalRetainedContact
import ThermalContactFit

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

/-- The measured pair count has two further readings. Its cube is
    the next peak. Its reciprocal is the square of the doubled ratio
    fitted at the nearest contact. -/
theorem thermal_census_peak (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k) (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mp : am_mul Q e o m p e) {U' : X → Prop} (peak : RadiusPeak Q e o U' x m) :
    ∃ d n h c T S v t l, K x x d ∧
      RadiusPeak Q e o (RetainedRows Q e o K L U') d n ∧ ro_less Q e o m n ∧
      ProjectionCensus Q e o m h c ∧ IntrinsicSum Q e m h ∧ am_mul Q e o h h c ∧
      PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
      ro_positive Q e o S ∧ IntrinsicSum Q T T v ∧ IntrinsicSum Q S S t ∧
      IntrinsicSum Q v t e ∧ am_mul Q e o h t e ∧ am_mul Q e o t t l ∧
      am_mul Q e o c l e ∧ hs_cube Q e o c n ∧
      (∀ z, am_mul Q e o z l e ↔ SameRow Q z c) ∧
      (∀ z, am_star Q e o z z → (hs_cube Q e o z n ↔ SameRow Q z c)) ∧
      (∀ y z, MatchedRows Q e o K L U' y → MatchedRows Q e o K L U' z →
        L y z d → SameRow Q y z) := by
  obtain ⟨d,n,h,c,kd,_,em,hh,hc,dd,mn,_,next,_,_,out⟩ := thermal_retained_peak w kc lp peak
  obtain ⟨g,a,T,S,v,t,_,_,_,_,_,_,_,_,_,_,mg,gg,_,_,ase,top,near,_,ps,tt,ss,vt,_⟩ :=
    thermal_contact_fit w kc lp two three five cm nm mp
  have gh := (an_group w).single mg (an_swap w em)
  have raw := (ag_rows w gh gh am_refl).mp gg
  obtain ⟨b,hS,_⟩ := am_total w (ad_axis w hh) S
  have bb := ad_right w (an_group w) raw hS hS ase
  obtain ⟨_,ht,_⟩ := am_total w (ad_axis w hh) t
  have he := am_move w ht am_refl am_refl ((an_group w).single (ag_distrib w ss hS hS ht) bb)
  obtain ⟨l,tl,_⟩ := am_total w (am_star_axis w (ro_self w (ro_add w ps.1 ps.1 ss))) t
  have cl := aq_quad w he he hh tl (am_one_left (x:=e))
  obtain ⟨u,cc,_⟩ := am_total w (ad_axis w cl) c
  have cu := aq_quad w hc hc hh cc dd
  have cube : hs_cube Q e o c n := ⟨u,cc,cu⟩
  have rc := rc_self w (count_mul w (rc_succ cm (an_swap w em)) (rc_succ cm (an_swap w em)) hh)
  refine ⟨d,n,h,c,T,S,v,t,l,kd,next,mn,(thermal_census_shape w cm em hh).mpr ⟨am_refl,am_refl⟩,
    em,hh,top,near,ps,tt,ss,vt,he,tl,cl,cube,?_,?_,
    fun y z my mz cell => out y z d (.inr ⟨my,mz,cell⟩) am_refl⟩
  · intro z
    have rl := am_closed w tl (ad_axis w tl)
    have nl : ¬ SameRow Q l o := fun lo => am_one_live w ((am_zero w cl).mpr (.inr lo))
    exact ⟨fun zl => (am_cancel w nl (aq_comm w zl rl) (aq_comm w cl rl)).mpr am_refl,
      fun eq => am_move w cl (am_rev eq) am_refl am_refl⟩
  intro z zz
  exact ⟨fun zn => hs_real_cube w zz rc zn cube,fun eq =>
    ⟨u,am_move w cc (am_rev eq) (am_rev eq) am_refl,am_move w cu (am_rev eq) am_refl am_refl⟩⟩

#print axioms thermal_census_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
