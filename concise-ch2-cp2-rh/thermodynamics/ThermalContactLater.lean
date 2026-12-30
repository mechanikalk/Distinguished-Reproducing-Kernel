import ThermalRetainedContact
import ThermalContactLaws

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

/-- After any positive continuation the new nearest contact touches
    no old row, although the old rows are all still present. The two
    changes of ratio and the thermodynamic comparisons refer to the
    actual two collections. -/
theorem thermal_contact_later (w : rw_marked Q e o f M D P)
    (ee : Q e e) (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    {V' : X → Prop} {t₀ : X}
    (nz : ¬ SameRow Q n o) (run : RetentionAfter Q e o K L (SameRow Q o) n V')
    (top : RadiusPeak Q e o V' d m) (near : NearestContact Q e o V' u t₀)
    (mt : am_mul Q e o m t₀ e) :
    ∀ j, rc_count Q e o j → ¬ SameRow Q j o →
      ∃ c W' y l z v, IntrinsicSum Q n j c ∧
        RetentionAfter Q e o K L V' j W' ∧ RetentionAfter Q e o K L (SameRow Q o) c W' ∧
        (∀ y, V' y → W' y) ∧ RadiusPeak Q e o W' y l ∧ ro_less Q e o m l ∧
        NearestContact Q e o W' z v ∧ Q y z ∧ L y z o ∧ am_mul Q e o l v e ∧
        (∀ b, V' b → ¬ Q b z) ∧
        ∃ C₁ C₂ S T y z i j B H R x W p q A G N,
        PeakRatio Q e o K L r s m C₁ ∧ PeakRatio Q e o K L r s l C₂ ∧
        PeakRatio Q e o K L r s t₀ T ∧ PeakRatio Q e o K L r s v S ∧
        ro_less Q e o v t₀ ∧ ro_less Q e o C₁ C₂ ∧
        ro_positive Q e o S ∧ ro_less Q e o S T ∧
        ModeGeometry Q e o K L r s S y z i j B H R ∧ SameRow Q i v ∧
        ModeGeometry Q e o K L r s T x W p q A G N ∧ SameRow Q p t₀ ∧
        (∀ t₀ v x y, EntropyBand Q e o A N t₀ v → EntropyBand Q e o B R x y →
          ro_less Q e o x v) ∧
        (∃ i j p q, EntropyBand Q e o B R i j ∧ EntropyBand Q e o A N p q ∧
          ro_less Q e o j p) ∧
        ∃ h d U V g F a b l u J Z E I C D' Y X₁ X₂,
          IntrinsicSum Q S h T ∧ IntrinsicSum Q C₁ h C₂ ∧ ro_positive Q e o h ∧ IntrinsicSum Q B d A ∧
          am_mul Q e o T A U ∧ am_mul Q e o S B V ∧ IntrinsicSum Q V g U ∧ ro_positive Q e o g ∧
          am_mul Q e o F R N ∧ RadialBand Q e o F a b ∧ am_mul Q e o S a l ∧ am_mul Q e o T b u ∧
          (∀ z c, EndpointTrial Q e o T S l u z c g ↔ SameRow Q z d ∧ SameRow Q c e) ∧
          IntrinsicSum Q h h Z ∧ IntrinsicSum Q g Z J ∧ ro_positive Q e o J ∧
          IntrinsicSum Q r A E ∧ IntrinsicSum Q r B I ∧ am_mul Q e o T E C ∧
          am_mul Q e o S I D' ∧ IntrinsicSum Q D' J C ∧
          EntropyBand Q e o d Y X₁ X₂ ∧ am_mul Q e o T X₁ J ∧ am_mul Q e o S X₂ J := by
  intro j cj nj
  obtain ⟨cm,nm,_⟩ := thermal_retained_count w k' l' nz run top
  obtain ⟨c,nj'⟩ := (an_group w).reversible.toProbeSum.total n j
  have nc := (ro_rise w (roc_nonnegative w (thermal_retention_count run))
    ⟨roc_nonnegative w cj,nj⟩ nj').2
  obtain ⟨W',next⟩ := thermal_retention_exists K L V' cj
  have after := thermal_retention_add w run next c nj'
  obtain ⟨_,y,l,z,v,cl,_,_,_,high,_,_,_,_,_,_,lv,_,hit,blank,least,_⟩ :=
    thermal_retained_contact w ee k' l' nc after
  obtain ⟨keep,b,a,_,later,_,_,_,growth⟩ := thermal_retention_growth w k' l' top next
  have ml := thermal_strict_weak w (growth nj).1 (high.2.2 b a later.1 later.2.1)
  have vt := thermal_contact_order w ⟨roc_nonnegative w cm,nm⟩ ml mt lv
  refine ⟨c,W',y,l,z,v,nj',next,after,keep,high,ml,least,hit,blank,lv,?_,
    thermal_contact_laws w k' l' two three five cm cl nm ml mt lv⟩
  intro b vb bz
  exact ro_strict w (thermal_le_lt w (near.2.2 b z v vb bz least.2.1) vt) am_refl

#print axioms thermal_contact_later
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
