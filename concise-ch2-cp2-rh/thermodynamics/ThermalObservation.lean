import ThermalObservedExtrema
import ThermalCoupledComplement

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

/-- Record a single independently measured collection, its extrema,
    the coupled modes and their direct endpoints. No relation to
    another collection occurs here. -/
def RetainedObservation (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (r s k i : X) (E' : X → Prop) (x z m p T S A N U V l h : X) : Prop :=
  RetentionAfter Q e o K L (SameRow Q o) i E' ∧
  RadiusPeak Q e o E' x m ∧ NearestContact Q e o E' z p ∧
  (∃ F G a b, CoupledModes Q e o K L r s m p T S F G a b A N U V) ∧
  (∃ t, am_mul Q e o s t k ∧ IntrinsicSum Q A t l) ∧ IntrinsicSum Q A A h

/-- Every positive count gives an observation. The count, sign and
    reciprocal facts used to compare observations are recoverable. -/
theorem thermal_observation_exists (w : rw_marked Q e o f M D P)
    (ee : Q e e) (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (ci : rc_count Q e o i) (ni : ¬ SameRow Q i o) :
    ∃ E' x z m p T S A N U V l h, RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h := by
  obtain ⟨E',run⟩ := thermal_retention_exists K L (SameRow Q o) ci
  obtain ⟨_,x,m,z,p,cm,nm,_,_,top,_,_,_,_,_,_,mp,_,_,_,near,_⟩ :=
    thermal_retained_contact w ee k' l' ni run
  obtain ⟨T,S,_,_,F,G,a,b,A,N,U,V,t,l,h,_,_,_,_,_,_,_,pair,st,_,sumA,aa,_⟩ :=
    thermal_coupled_at w k' l' two three five cm nm mp
  exact ⟨E',x,z,m,p,T,S,A,N,U,V,l,h,run,top,near,⟨F,G,a,b,pair⟩,⟨t,st,sumA⟩,aa⟩

/-- Recover positivity of the fitted ratios and certify the direct interval for
    every choice of representatives of a single observation. -/
theorem thermal_observation_read (w : rw_marked Q e o f M D P)
    (ee : Q e e) (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    {E' : X → Prop} (first : RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h) :
    rc_count Q e o m ∧ ¬ SameRow Q m o ∧ ro_positive Q e o x ∧
    am_mul Q e o x x m ∧ am_mul Q e o x z e ∧ am_mul Q e o m p e ∧
    ro_positive Q e o T ∧ ro_positive Q e o S ∧
    (∃ t, ro_positive Q e o t ∧ IntrinsicSum Q A t l) ∧
    EntropyBand Q e o A N l h := by
  obtain ⟨run,top,near,⟨F,G,a,b,pair⟩,⟨d,sd,ad⟩,aa⟩ := first
  obtain ⟨cm,nm,px,xx,xz,mp⟩ := thermal_observed_extrema w ee k' l' run top near
  obtain ⟨T',S',_,_,F',G',a',b',A',N',U',V',_,_,_,_,_,pt,ps,_,_,_,later,_⟩ :=
    thermal_coupled_at w k' l' two three five cm nm mp
  obtain ⟨⟨_,_,tt,ss,tu⟩,unique⟩ := thermal_coupled_complement w two mp pair
  obtain ⟨eqT,eqS⟩ := unique _ _ _ _ _ _ _ _ _ _ later
  obtain ⟨t,u,v,st,p,sumA,av,band⟩ := thermal_coupled_band w two three five tt ss tu pair
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have td := (am_cancel w (ro_rise w pr.1 (ro_unit w) three).2 st sd).mpr am_refl
  have ul := (an_group w).single ((ag_rows w am_refl td am_refl).mp sumA) ad
  have vh := (an_group w).single av aa
  obtain ⟨i',j',raw,ai,aj⟩ := band
  exact ⟨cm,nm,px,xx,xz,mp,ro_pos_transfer w pt (am_rev eqT),ro_pos_transfer w ps (am_rev eqS),
    ⟨d,ro_pos_transfer w p td,ad⟩,i',j',raw,(ag_rows w am_refl am_refl ul).mp ai,
    (ag_rows w am_refl am_refl vh).mp aj⟩

#print axioms RetainedObservation
#print axioms thermal_observation_exists
#print axioms thermal_observation_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
