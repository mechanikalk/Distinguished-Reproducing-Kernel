import ThermalPeakSpread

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

/-- Precision at every positive scalar for the distance to the
    threshold is equivalent to cofinality of the recovered counts. -/
theorem thermal_peak_cofinal (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k) :
    (∀ g, ro_positive Q e o g →
      ∃ n V' x m T u t v, ¬ SameRow Q n o ∧
        RetentionAfter Q e o K L (SameRow Q o) n V' ∧ RadiusPeak Q e o V' x m ∧
        PeakRatio Q e o K L r s m T ∧ IntrinsicSum Q T T u ∧ IntrinsicSum Q u t e ∧
        am_mul Q e o g t v ∧ ro_less Q e o v e) ↔
    ∀ g, ro_positive Q e o g → ∃ n, rc_count Q e o n ∧ ro_less Q e o g n := by
  constructor
  · intro high g pg
    obtain ⟨n,V',x,m,T,u,t,v,nz,run,top,best,tt,ut,gt,ve⟩ := high g pg
    obtain ⟨cm,nm,_⟩ := thermal_retained_count w k' l' nz run top
    obtain ⟨h,mh⟩ := (an_group w).reversible.toProbeSum.total m e
    exact ⟨h,rc_succ cm mh,(thermal_peak_spread w k' l' two three five cm nm
      best tt ut gt mh).mp ve⟩
  intro cover g pg
  obtain ⟨n,cn,gn⟩ := cover g pg
  have nz := ((ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pg) gn)).2
  obtain ⟨V',x,m,run,top,cm,nm,le⟩ := thermal_retention_radius w k' l' cn nz
  obtain ⟨h,_,T,_,_,_,_,_,_,_,u,t,mh,_,_,_,_,_,_,_,_,_,tt,ut,_,_,_,best,_⟩ :=
    thermal_peak_modes w k' l' two three five cm nm
  obtain ⟨v,gt,_⟩ := am_total w (am_star_axis w (ro_self w pg.1)) t
  have gh := ro_trans w gn (thermal_le_lt w le (roc_next w mh))
  exact ⟨n,V',x,m,T,u,t,v,nz,run,top,best,tt,ut,gt,
    (thermal_peak_spread w k' l' two three five cm nm best tt ut gt mh).mpr gh⟩

#print axioms thermal_peak_cofinal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
