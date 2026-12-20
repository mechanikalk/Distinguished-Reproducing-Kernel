import RHPolarSelection
import ThermalCountModes
import ThermalWeightGrowth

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

/-- The two measured modes and retained evaluations meet at the same
    squared radii. The greatest fitting ratio has the same cutoff as
    the amplitude test, with energy and entropy changes at every
    positive continuation. No evolution or choice of ratio is assumed. -/
theorem thermal_retained_modes (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := ∃ r s, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
      rc_count Q e o e ∧ ¬ SameRow Q e o ∧
      (∀ a b d, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q b o →
        IntrinsicSum Q b b d → ro_less Q e o d a →
        ∃ Y B Z, ModeReading Q e o K L a b Y B Z ∧
          (∀ x, ∃ y q R S V A F, WeightedStep Q e o K L a b x y q R S V ∧
            StepLoss Q e o R S Y B A F) ∧
          ∀ x z r s y q R S V A F i p T U W C J, ap_value Q e o x x r →
            ap_value Q e o z z s → ro_less Q e o r s →
            WeightedStep Q e o K L a b x y q R S V → StepLoss Q e o R S Y B A F →
            WeightedStep Q e o K L a b z i p T U W → StepLoss Q e o T U Y B C J →
            ro_less Q e o A C ∧ ro_less Q e o F J) ∧
      (∀ m, rc_count Q e o m → ¬ SameRow Q m o →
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
              am_mul Q e o j z t ∧ ro_less Q e o t e)) ∧
      ((∀ g, ro_positive Q e o g →
        ∃ n V' x m T u t v, ¬ SameRow Q n o ∧
          RetentionAfter Q e o K L (SameRow Q o) n V' ∧ RadiusPeak Q e o V' x m ∧
          PeakRatio Q e o K L r s m T ∧ IntrinsicSum Q T T u ∧ IntrinsicSum Q u t e ∧
          am_mul Q e o g t v ∧ ro_less Q e o v e) ↔
      ∀ g, ro_positive Q e o g → ∃ n, rc_count Q e o n ∧ ro_less Q e o g n) ∧
      ∀ n, rc_count Q e o n → ¬ SameRow Q n o →
        ∃ V' x m T u t v h, RetentionAfter Q e o K L (SameRow Q o) n V' ∧
          RadiusPeak Q e o V' x m ∧ rc_count Q e o m ∧ ¬ SameRow Q m o ∧ RadialLe Q e o n m ∧
          PeakRatio Q e o K L r s m T ∧ (∀ S, PeakRatio Q e o K L r s m S → SameRow Q S T) ∧
          ro_positive Q e o T ∧ IntrinsicSum Q T T u ∧ IntrinsicSum Q u t e ∧
          IntrinsicSum Q m e h ∧ am_mul Q e o h t e ∧ ro_positive Q e o t ∧
          RadialCell Q e o h u m ∧ am_mul Q e o n t v ∧ ro_less Q e o v e ∧
          (∀ b, rc_count Q e o b → ¬ SameRow Q b o →
            ∃ S d, am_mul Q e o n S b ∧ ro_positive Q e o S ∧ IntrinsicSum Q b b d ∧
              (AmplitudeDecay Q e o K L n b ↔ ro_less Q e o d n) ∧
              (AmplitudeDecay Q e o K L n b ↔ ModesWithin Q e o K L r s m S) ∧
              (AmplitudeDecay Q e o K L n b ↔ ro_less Q e o S T)) ∧
          ∀ j, rc_count Q e o j → ¬ SameRow Q j o →
            ∃ c W' y l, IntrinsicSum Q n j c ∧ RetentionAfter Q e o K L V' j W' ∧
              RetentionAfter Q e o K L (SameRow Q o) c W' ∧
              RadiusPeak Q e o W' y l ∧ rc_count Q e o l ∧ ro_less Q e o m l ∧
              (∀ S, ModesWithin Q e o K L r s m S → ModesWithin Q e o K L r s l S) ∧
              (∃ S T, PeakRatio Q e o K L r s m S ∧ PeakRatio Q e o K L r s l T ∧
                ModesWithin Q e o K L r s l S ∧ ¬ ModesWithin Q e o K L r s m T ∧ ro_less Q e o S T) ∧
              (∃ r₀ s₀ u Y B h t d c j₀ H T E C J A F A' F' g,
                IntrinsicSum Q e e r₀ ∧ IntrinsicSum Q r₀ e s₀ ∧ IntrinsicSum Q e u o ∧
                am_mul Q e o s₀ Y u ∧ am_mul Q e o r₀ B u ∧
                ShellRow Q e o K L x h t d c j₀ ∧ ShellRow Q e o K L y H T E C J ∧
                StepLoss Q e o d c Y B A F ∧ StepLoss Q e o E C Y B A' F' ∧
                ro_positive Q e o g ∧ IntrinsicSum Q A g A' ∧ ShellWeight Q e o K L Y B h d j₀ H g ∧
                ∀ v, ShellWeight Q e o K L Y B h d j₀ H v ↔ SameRow Q v g) ∧
              (∃ S T y z i j B H R x W p q A G N,
                PeakRatio Q e o K L r s m S ∧ PeakRatio Q e o K L r s l T ∧
                ro_positive Q e o S ∧ ro_less Q e o S T ∧
                ModeGeometry Q e o K L r s S y z i j B H R ∧ SameRow Q i m ∧
                ModeGeometry Q e o K L r s T x W p q A G N ∧ SameRow Q p l ∧
                (∀ t v x y, EntropyBand Q e o A N t v → EntropyBand Q e o B R x y →
                  ro_less Q e o x v) ∧
                (∃ i j p q, EntropyBand Q e o B R i j ∧ EntropyBand Q e o A N p q ∧
                  ro_less Q e o j p) ∧
                ∃ h d U V g F a b l u J Z E I C D' Y X₁ X₂,
                  IntrinsicSum Q S h T ∧ IntrinsicSum Q B d A ∧
                  am_mul Q e o T A U ∧ am_mul Q e o S B V ∧ IntrinsicSum Q V g U ∧ ro_positive Q e o g ∧
                  am_mul Q e o F R N ∧ RadialBand Q e o F a b ∧ am_mul Q e o S a l ∧ am_mul Q e o T b u ∧
                  (∀ z c, EndpointTrial Q e o T S l u z c g ↔ SameRow Q z d ∧ SameRow Q c e) ∧
                  IntrinsicSum Q h h Z ∧ IntrinsicSum Q g Z J ∧ ro_positive Q e o J ∧
                  IntrinsicSum Q r A E ∧ IntrinsicSum Q r B I ∧ am_mul Q e o T E C ∧
                  am_mul Q e o S I D' ∧ IntrinsicSum Q D' J C ∧
                  EntropyBand Q e o d Y X₁ X₂ ∧ am_mul Q e o T X₁ J ∧ am_mul Q e o S X₂ J)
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
  exact ⟨r,s,two,three,count_one w,am_one_live w,
    fun _ _ _ ca cb nb bd low => thermal_weight_growth w k' l' ca cb nb bd low,
    fun _ cm nm => thermal_peak_modes w k' l' two three five cm nm,
    thermal_peak_cofinal w k' l' two three five,
    fun _ cn nz => thermal_count_modes w k' l' two three five cn nz⟩

#print axioms thermal_retained_modes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
