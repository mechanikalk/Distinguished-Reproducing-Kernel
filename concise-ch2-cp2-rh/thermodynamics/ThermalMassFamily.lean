import ThermalMassReport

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

/-- A common least upper value for every pair of covering reports
    passing the two channel tests. Both canonical reports exist. -/
theorem thermal_mass_family (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mh : IntrinsicSum Q m e h) (hh : IntrinsicSum Q h h n) :
    ∃ X₁ B₁ Z₁ X₂ B₂ Z₂ Z G₁ L₁ G₂ L₂,
      ModeReading Q e o K L n m X₁ B₁ Z₁ ∧ ModeReading Q e o K L n e X₂ B₂ Z₂ ∧
      ro_positive Q e o Z₁ ∧ ro_positive Q e o Z₂ ∧
      am_mul Q e o Z₁ Z₂ Z ∧ ro_positive Q e o Z ∧
      (∃ r s g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e g o ∧
        am_mul Q e o s G₁ g ∧ am_mul Q e o r L₁ g) ∧
      (∃ r s g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e g o ∧
        am_mul Q e o s G₂ g ∧ am_mul Q e o r L₂ g) ∧
      ChannelCoverage Q e o K L n m (TotalReport Q e o X₁ B₁) ∧
      ChannelComposition Q e o K L n m (TotalReport Q e o X₁ B₁) ∧
      ChannelWindow Q e o K L n m G₁ L₁ (TotalReport Q e o X₁ B₁) ∧
      ChannelCoverage Q e o K L n e (TotalReport Q e o X₂ B₂) ∧
      ChannelComposition Q e o K L n e (TotalReport Q e o X₂ B₂) ∧
      ChannelWindow Q e o K L n e G₂ L₂ (TotalReport Q e o X₂ B₂) ∧
      (∀ t, (∀ v, EmittedLoss Q e o K L n m (TotalReport Q e o X₁ B₁) v →
        RadialLe Q e o v t) ↔ RadialLe Q e o Z₁ t) ∧
      (∀ t, (∀ v, EmittedLoss Q e o K L n e (TotalReport Q e o X₂ B₂) v →
        RadialLe Q e o v t) ↔ RadialLe Q e o Z₂ t) ∧
      ∀ R J : X → X → X → X → Prop,
        ChannelCoverage Q e o K L n m R → ChannelComposition Q e o K L n m R →
        ChannelWindow Q e o K L n m G₁ L₁ R →
        ChannelCoverage Q e o K L n e J → ChannelComposition Q e o K L n e J →
        ChannelWindow Q e o K L n e G₂ L₂ J →
        (∀ v, EmittedProduct Q e o K L n m e R J v → ro_positive Q e o v ∧ ro_less Q e o v Z) ∧
        (∀ h, ro_positive Q e o h → ∃ v g, EmittedProduct Q e o K L n m e R J v ∧
          IntrinsicSum Q v g Z ∧ ro_positive Q e o g ∧ ro_less Q e o g h) ∧
        ∀ t, (∀ v, EmittedProduct Q e o K L n m e R J v → RadialLe Q e o v t) ↔ RadialLe Q e o Z t := by
  have ch := rc_succ cm mh
  have cn := count_add w ch ch hh
  obtain ⟨u,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  have mn := thermal_add_lt w (roc_next w mh) (roc_next w mh) mm hh
  have eh : ro_less Q e o e h := ⟨m,⟨roc_nonnegative w cm,nm⟩,an_swap w mh⟩
  have en := thermal_add_lt w eh eh two hh
  obtain ⟨X₁,B₁,Z₁,G₁,L₁,first,raw,p₁,q₁,r₁,zb,cov,law,win,rep,sup⟩ :=
    thermal_mass_report w k' l' two three cn cm nm mm mn
  obtain ⟨X₂,B₂,Z₂,G₂,L₂,last,raw',p₂,q₂,r₂,zc,cov',law',win',rep',sup'⟩ :=
    thermal_mass_report w k' l' two three cn (count_one w) (am_one_live w) two en
  obtain ⟨Z,prod,_⟩ := am_total w (am_star_axis w (ro_self w r₁.1)) Z₂
  refine ⟨X₁,B₁,Z₁,X₂,B₂,Z₂,Z,G₁,L₁,G₂,L₂,first,last,r₁,r₂,prod,ro_times w r₁ r₂ prod,
    raw,raw',cov,law,win,cov',law',win',sup,sup',?_⟩
  intro R J c₁ l₁ w₁ c₂ l₂ w₂
  exact thermal_mass_sup w k' l' cn cm nm (count_one w) (am_one_live w) mm mn two en
    first last p₁ q₁ r₁ p₂ q₂ r₂ zb zc c₁ (rep R c₁ l₁ w₁) c₂ (rep' J c₂ l₂ w₂) prod

#print axioms thermal_mass_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
