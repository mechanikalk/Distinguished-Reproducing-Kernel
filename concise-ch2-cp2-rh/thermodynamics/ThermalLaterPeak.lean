import ThermalPeakCofinal
import ThermalPeakWeight
import ThermalPeakLaws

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

/-- Start at an observed peak after a positive number of readings.
    Every positive continuation has strictly greater radial weight,
    greater maximal ratio and strictly separated entropy readings. -/
theorem thermal_later_peak (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    {V' : X → Prop} (nz : ¬ SameRow Q n o)
    (run : RetentionAfter Q e o K L (SameRow Q o) n V')
    (peak : RadiusPeak Q e o V' x m)
    (cj : rc_count Q e o j) (jz : ¬ SameRow Q j o) :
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
  obtain ⟨cm,nm,_⟩ := thermal_retained_count w k' l' nz run peak
  obtain ⟨W',more⟩ := thermal_retention_exists K L V' cj
  obtain ⟨c,nj⟩ := (an_group w).reversible.toProbeSum.total n j
  obtain ⟨_,y,l,_,top,_,_,cnt,gt⟩ := thermal_retention_growth w k' l' peak more
  have ml := (gt jz).1
  have retain : ∀ S, ModesWithin Q e o K L r s m S → ModesWithin Q e o K L r s l S := by
    rintro S ⟨a,b,p,q,A,G,N,geo,pm,qm⟩
    exact ⟨a,b,p,q,A,G,N,geo,thermal_le_trans w pm (thermal_weak ml),
      thermal_le_trans w qm (thermal_weak ml)⟩
  have laws := thermal_peak_laws w k' l' two three five cm (cnt cm) nm ml
  refine ⟨c,W',y,l,nj,more,thermal_retention_add w run more c nj,top,cnt cm,ml,retain,?_,
    thermal_peak_weight w k' l' peak.2.1 top.2.1 ml,
    laws⟩
  obtain ⟨S,T,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cold,hot,_,lt,_⟩ := laws
  exact ⟨S,T,cold,hot,retain _ cold.1,
    fun hit => ro_strict w (thermal_le_lt w (cold.2 _ hit) lt) am_refl,lt⟩

#print axioms thermal_later_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
