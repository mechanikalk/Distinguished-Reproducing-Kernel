import RHPolarSelection
import ThermalMassStages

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

/-- The same output witnesses both reports. Their product has a
    sharp upper value, fixed by all covering reports passing the two
    tests. Compare this value to the four measured modes at the actual
    stages. No state count, physical evolution or entropy law is assumed. -/
theorem thermal_mass_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := ∃ r s c k d g H, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
      am_mul Q e o r r c ∧ IntrinsicSum Q r s k ∧ am_mul Q e o s s d ∧
      am_mul Q e o s r g ∧ am_mul Q e o g g H ∧
      rc_count Q e o e ∧ ¬ SameRow Q e o ∧
      (∀ m h n, rc_count Q e o m → ¬ SameRow Q m o → IntrinsicSum Q m e h →
        IntrinsicSum Q h h n →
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
            ∀ t, (∀ v, EmittedProduct Q e o K L n m e R J v → RadialLe Q e o v t) ↔ RadialLe Q e o Z t) ∧
      (∀ m p T S F G a b A N U V, rc_count Q e o m → ¬ SameRow Q m o → am_mul Q e o m p e →
        PeakRatio Q e o K L r s m T → PeakRatio Q e o K L r s p S →
        CoupledModes Q e o K L r s m p T S F G a b A N U V →
        ∃ h n X₁ B₁ Z₁ X₂ B₂ Z₂ Z,
          IntrinsicSum Q m e h ∧ IntrinsicSum Q h h n ∧ rc_count Q e o n ∧
          am_mul Q e o n T m ∧ am_mul Q e o n S e ∧
          ModeReading Q e o K L n m X₁ B₁ Z₁ ∧ ModeReading Q e o K L n e X₂ B₂ Z₂ ∧
          am_mul Q e o Z₁ Z₂ Z ∧ ro_positive Q e o Z ∧
          (∀ v, EmittedProduct Q e o K L n m e
            (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) v →
            ro_positive Q e o v ∧ ro_less Q e o v Z) ∧
          (∃ v, EmittedProduct Q e o K L n m e
            (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) v ∧
            ro_positive Q e o v ∧ ro_less Q e o v Z) ∧
          (∀ t, (∀ v, EmittedProduct Q e o K L n m e
            (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) v → RadialLe Q e o v t) ↔
            RadialLe Q e o Z t) ∧
          ro_less Q e o Z e ∧ ¬ rc_count Q e o Z ∧
          (rc_count Q e o N → ∃ v, rc_count Q e o v ∧ ¬ SameRow Q v o ∧ am_mul Q e o m v d) ∧
          ro_positive Q e o F ∧ IntrinsicSum Q r a F ∧ IntrinsicSum Q a b A ∧
          (∃ t u, am_mul Q e o H Z t ∧ am_mul Q e o s t u ∧ IntrinsicSum Q G u s) ∧
          ∃ z l i y j, am_mul Q e o s F z ∧ IntrinsicSum Q z c l ∧
            am_mul Q e o d Z i ∧ am_mul Q e o l i e ∧ am_mul Q e o d F y ∧
            am_mul Q e o y y j ∧ am_mul Q e o j Z N) ∧
      ∀ i, rc_count Q e o i → ¬ SameRow Q i o →
        ∃ E' x m z p, RetentionAfter Q e o K L (SameRow Q o) i E' ∧
          RadiusPeak Q e o E' x m ∧ NearestContact Q e o E' z p ∧ Q x z ∧
          rc_count Q e o m ∧ ¬ SameRow Q m o ∧ am_mul Q e o m p e ∧
          ∃ T S F G a b A N U V l j n X₁ B₁ X₂ B₂ Z,
            PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
            CoupledModes Q e o K L r s m p T S F G a b A N U V ∧
            EntropyBand Q e o A N l j ∧
            am_mul Q e o n T m ∧ am_mul Q e o n S e ∧
            ro_positive Q e o Z ∧ ro_less Q e o Z e ∧ ¬ rc_count Q e o Z ∧
            (∃ v, EmittedProduct Q e o K L n m e
              (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) v ∧
              ro_positive Q e o v ∧ ro_less Q e o v Z) ∧
            (∀ t, (∀ v, EmittedProduct Q e o K L n m e
              (TotalReport Q e o X₁ B₁) (TotalReport Q e o X₂ B₂) v → RadialLe Q e o v t) ↔
              RadialLe Q e o Z t) ∧
            (∃ t u, am_mul Q e o H Z t ∧ am_mul Q e o s t u ∧ IntrinsicSum Q G u s) ∧
            ∀ w', rc_count Q e o w' → ¬ SameRow Q w' o →
              ∃ f' H' y m' z' p', IntrinsicSum Q i w' f' ∧ RetentionAfter Q e o K L E' w' H' ∧
                RetentionAfter Q e o K L (SameRow Q o) f' H' ∧ (∀ q, E' q → H' q) ∧
                RadiusPeak Q e o H' y m' ∧ NearestContact Q e o H' z' p' ∧ Q y z' ∧
                rc_count Q e o m' ∧ am_mul Q e o m' p' e ∧ ro_less Q e o m m' ∧ ro_less Q e o d m' ∧
                ∃ T' S' F' G' a' b' A' N' U' V' l' j' n' Y₁ C₁ Y₂ C₂ Z',
                  PeakRatio Q e o K L r s m' T' ∧ PeakRatio Q e o K L r s p' S' ∧
                  CoupledModes Q e o K L r s m' p' T' S' F' G' a' b' A' N' U' V' ∧
                  EntropyBand Q e o A' N' l' j' ∧ ro_less Q e o j l' ∧
                  am_mul Q e o n' T' m' ∧ am_mul Q e o n' S' e ∧
                  ro_positive Q e o Z' ∧ ¬ rc_count Q e o Z' ∧
                  (∀ t, (∀ v, EmittedProduct Q e o K L n' m' e
                    (TotalReport Q e o Y₁ C₁) (TotalReport Q e o Y₂ C₂) v → RadialLe Q e o v t) ↔
                    RadialLe Q e o Z' t) ∧
                  (∃ t u, am_mul Q e o H Z' t ∧ am_mul Q e o s t u ∧ IntrinsicSum Q G' u s) ∧
                  ro_less Q e o G G' ∧ ro_less Q e o N N' ∧ ¬ rc_count Q e o N' ∧
                  ro_less Q e o Z' Z ∧
                  ∃ t q h u v, am_mul Q e o t Z' Z ∧ RadialCell Q e o t q h ∧
                    IntrinsicSum Q F u F' ∧ IntrinsicSum Q A v A' ∧
                    ro_positive Q e o h ∧ ro_less Q e o h u ∧ ro_less Q e o u v ∧
                    ∀ i k, RadialBand Q e o t i k → ro_less Q e o i v
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨s,three⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨k,five⟩ := (an_group w).reversible.toProbeSum.total r s
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨c,four,_⟩ := am_total w (am_star_axis w (ro_self w pr.1)) r
  obtain ⟨d,nine,_⟩ := am_total w (am_star_axis w (ro_self w ps.1)) s
  obtain ⟨g,six,_⟩ := am_total w (ad_axis w nine) r
  obtain ⟨H,gg,_⟩ := am_total w (am_closed w six (ad_axis w four)) g
  exact ⟨r,s,c,k,d,g,H,two,three,four,five,nine,six,gg,count_one w,am_one_live w,
    fun _ _ _ cm nm mh hh => thermal_mass_family w k' l' two three cm nm mh hh,
    fun _ _ _ _ _ _ _ _ _ _ _ _ cm nm mp outer inner pair =>
      thermal_mass_state w k' l' two three five six four nine gg cm nm mp outer inner pair,
    fun _ ci ni => thermal_mass_stages w ee k' l' two three five six four nine gg ci ni⟩

#print axioms thermal_mass_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
