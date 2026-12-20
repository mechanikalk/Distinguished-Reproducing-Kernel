import ThermalLaterPeak
import ThermalPeakThreshold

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

/-- A single peak realizes the ratio ceiling, its count precision
    and the threshold test for every positive b. A later reading
    retains the whole previous ratio range and strictly enlarges it. -/
theorem thermal_count_modes (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (cn : rc_count Q e o n) (nz : ¬ SameRow Q n o) :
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
              EntropyBand Q e o d Y X₁ X₂ ∧ am_mul Q e o T X₁ J ∧ am_mul Q e o S X₂ J) := by
  obtain ⟨V',x,m,run,top,cm,nm,le⟩ := thermal_retention_radius w k' l' cn nz
  obtain ⟨h,_,T,_,_,_,_,_,_,_,u,t,mh,_,_,_,pt,_,_,_,_,_,tt,ut,ht,ps,cell,best,only,_⟩ :=
    thermal_peak_modes w k' l' two three five cm nm
  obtain ⟨v,nt,_⟩ := am_total w (am_star_axis w (rc_self w cn)) t
  have ve := (thermal_peak_spread w k' l' two three five cm nm best tt ut nt mh).mpr
    (thermal_le_lt w le (roc_next w mh))
  exact ⟨V',x,m,T,u,t,v,h,run,top,cm,nm,le,best,only,pt,tt,ut,mh,ht,ps,cell,nt,ve,
    fun _ cb nb => thermal_peak_threshold w k' l' two three five cn nz cb nb cm nm le best,
    fun _ cj jz => thermal_later_peak w k' l' two three five nz run top cj jz⟩

#print axioms thermal_count_modes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
