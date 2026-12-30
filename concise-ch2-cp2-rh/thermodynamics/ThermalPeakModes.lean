import ThermalModeRange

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

/-- A greatest ratio among the actual measured pairs within the radius.
    The definition leaves existence and the location of the maximum open. -/
def PeakRatio (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (r s m T : X) : Prop :=
  ModesWithin Q e o K L r s m T ∧
  ∀ S, ModesWithin Q e o K L r s m S → RadialLe Q e o S T

theorem thermal_peak_ratio_unique (w : rw_marked Q e o f M D P)
    (first : PeakRatio Q e o K L r s m T) (other : PeakRatio Q e o K L r s m S) :
    SameRow Q S T := by
  obtain ⟨g,ng,sg⟩ := first.2 _ other.1
  exact (rc_add_zero w (thermal_gap_vanishes w sg ng (other.2 _ first.1) am_refl)).mp sg

/-- At every positive count radius m the greatest ratio is attained
    by the counts 2(1+m), m. The first quadrance is twice this ratio,
    and the complementary spread is the inverse of 1+m. -/
theorem thermal_peak_modes (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ h a T x W p q A G N u t, IntrinsicSum Q m e h ∧ IntrinsicSum Q h h a ∧
      rc_count Q e o a ∧ am_mul Q e o a T m ∧ ro_positive Q e o T ∧
      ModeGeometry Q e o K L r s T x W p q A G N ∧
      ro_positive Q e o p ∧ ro_positive Q e o q ∧ SameRow Q p m ∧ ro_less Q e o q m ∧
      IntrinsicSum Q T T u ∧ IntrinsicSum Q u t e ∧ am_mul Q e o h t e ∧
      ro_positive Q e o t ∧ RadialCell Q e o h u m ∧
      PeakRatio Q e o K L r s m T ∧
      (∀ S, PeakRatio Q e o K L r s m S → SameRow Q S T) ∧
      (∀ j, rc_count Q e o j →
        ∃ l u z t, EntropyBand Q e o A N l u ∧ IntrinsicSum Q l z u ∧
          am_mul Q e o j z t ∧ ro_less Q e o t e) := by
  obtain ⟨h,mh⟩ := (an_group w).reversible.toProbeSum.total m e
  obtain ⟨a,hh⟩ := (an_group w).reversible.toProbeSum.total h h
  obtain ⟨d,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  have ch := rc_succ cm mh
  have ca := count_add w ch ch hh
  have low := thermal_add_lt w (roc_next w mh) (roc_next w mh) mm hh
  obtain ⟨T,x,W,p,q,A,G,N,atm,pt,geo,pp,pq,prec⟩ :=
    thermal_law_sample w k' l' two three five ca cm nm mm low
  obtain ⟨_,qp,u,t,tt,ut,xt,ps,cell⟩ := thermal_outer_mode w two three geo pt
  have rh := am_star_axis w (rc_self w ch)
  have h2 := aq_comm w (thermal_twice w two hh) rh
  obtain ⟨v,hu,_⟩ := am_total w rh u
  have hu' := am_move w hu am_refl am_refl (am_rev
    (am_assoc w h2 (thermal_twice w two tt) atm hu))
  obtain ⟨z,hz,_⟩ := am_total w rh t
  have ze := (an_group w).cancel (ag_distrib w ut hu' hz (am_one_right w rh)) mh am_refl
  have ht := am_move w hz am_refl am_refl ze
  have xh := (am_cancel w ps.2 (am_reverse w xt) (am_reverse w ht)).mpr am_refl
  have ex := (thermal_cell_read w cell).2.2.2.1
  have pm := (an_group w).cancel ex (an_swap w mh) xh
  obtain ⟨fits,maximal,_⟩ := thermal_mode_maximum w two three geo pt pm
  have best : PeakRatio Q e o K L r s m T := ⟨fits,maximal⟩
  exact ⟨h,a,T,x,W,p,q,A,G,N,u,t,mh,hh,ca,atm,pt,geo,pp,pq,pm,
    ro_lt_rows w qp am_refl pm,tt,ut,ht,ps,
    (thermal_cell_iff w).mpr ⟨an_swap w mh,roc_nonnegative w cm,t,ht,ut⟩,
    best,fun _ => thermal_peak_ratio_unique w best,prec⟩

#print axioms PeakRatio
#print axioms thermal_peak_ratio_unique
#print axioms thermal_peak_modes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
