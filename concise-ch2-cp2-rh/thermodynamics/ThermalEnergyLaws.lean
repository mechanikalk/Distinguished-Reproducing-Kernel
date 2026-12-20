import RHPolarSelection
import ThermalLawExample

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

/-- The two measured quotient shells fix the translation and
    common scale when both evaluations reproduce the actual
    change. The origin and two distinct count ratios occur. -/
theorem thermal_energy_laws (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := ∃ r s k, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
      ModeGeometry Q e o K L r s o e e o o o o e ∧
      (∀ a b d, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q b o →
        IntrinsicSum Q b b d → ro_less Q e o d a →
        ∃ T x W p q A G N, am_mul Q e o a T b ∧ ro_positive Q e o T ∧
          ModeGeometry Q e o K L r s T x W p q A G N ∧ ro_positive Q e o p ∧
          ro_positive Q e o q ∧ (∀ m, rc_count Q e o m →
          ∃ l u z t, EntropyBand Q e o A N l u ∧ IntrinsicSum Q l z u ∧
            am_mul Q e o m z t ∧ ro_less Q e o t e)) ∧
      (∀ T x W p q A G N, ModeGeometry Q e o K L r s T x W p q A G N →
        ro_positive Q e o T → ro_positive Q e o p → ro_positive Q e o q →
        ∃ a b l u g, RadialBand Q e o N a b ∧ am_mul Q e o o a l ∧ SameRow Q l o ∧
          am_mul Q e o T b u ∧ am_mul Q e o T A g ∧ ro_positive Q e o g ∧
          ∀ z c, EndpointTrial Q e o T o l u z c g ↔ SameRow Q z A ∧ SameRow Q c e) ∧
      (∀ T x W p q A G N S y z i j B H R,
        ModeGeometry Q e o K L r s T x W p q A G N →
        ModeGeometry Q e o K L r s S y z i j B H R →
        ro_positive Q e o T → ro_real_square Q e o S →
        ro_positive Q e o p → ro_positive Q e o q → ro_less Q e o S T →
        ∃ h d U V g X₁ X₂ A₁ A₂ B₁ B₂ F a b l u m n,
          IntrinsicSum Q S h T ∧ ro_positive Q e o h ∧ IntrinsicSum Q B d A ∧
          ro_positive Q e o d ∧ am_mul Q e o T A U ∧ am_mul Q e o S B V ∧
          IntrinsicSum Q V g U ∧ ro_positive Q e o g ∧
          am_mul Q e o X₁ y x ∧ am_mul Q e o X₂ z W ∧
          RadialCell Q e o X₁ A₁ B₁ ∧ RadialCell Q e o X₂ A₂ B₂ ∧
          am_mul Q e o X₁ X₂ F ∧ am_mul Q e o F R N ∧
          IntrinsicSum Q A₁ A₂ a ∧ IntrinsicSum Q B₁ B₂ b ∧
          ro_positive Q e o a ∧ ro_positive Q e o b ∧ RadialBand Q e o F a b ∧
          am_mul Q e o S a l ∧ am_mul Q e o h B l ∧
          am_mul Q e o T b u ∧ am_mul Q e o h A u ∧
          am_mul Q e o T d m ∧ am_mul Q e o S d n ∧ IntrinsicSum Q m l g ∧ IntrinsicSum Q n u g ∧
          (∀ z c v, EndpointTrial Q e o T S l u z c v ↔ am_mul Q e o c d z ∧ am_mul Q e o c g v) ∧
          (∀ z c, EndpointTrial Q e o T S l u z c g ↔ SameRow Q z d ∧ SameRow Q c e) ∧
          (ro_positive Q e o S →
            ∃ C Z Y k J E I m n q v p t x y, am_mul Q e o S C T ∧
              (∃ a, hs_pair Q e o true e a e a C) ∧ am_mul Q e o C C Z ∧ am_mul Q e o Z F Y ∧
              IntrinsicSum Q h h k ∧ IntrinsicSum Q g k J ∧ ro_positive Q e o J ∧
              IntrinsicSum Q r A E ∧ IntrinsicSum Q r B I ∧
              am_mul Q e o T E m ∧ am_mul Q e o S I n ∧ IntrinsicSum Q n J m ∧
              RadialBand Q e o Y q v ∧ am_mul Q e o T q p ∧ am_mul Q e o S v t ∧
              IntrinsicSum Q d q x ∧ IntrinsicSum Q d v y ∧ EntropyBand Q e o d Y x y ∧
              am_mul Q e o T x J ∧ am_mul Q e o S y J ∧
              (∀ z c, EndpointTrial Q e o T S p t z c J ↔ SameRow Q z d ∧ SameRow Q c e) ∧
              ∀ z c, EntropyBand Q e o d Y z c ↔
                ∃ x y i j, EntropyBand Q e o d F x y ∧ EntropyBand Q e o o Z i j ∧
                  IntrinsicSum Q x i z ∧ IntrinsicSum Q y j c) ∧
          ∃ X' Y', IntrinsicSum Q d a X' ∧ IntrinsicSum Q d b Y' ∧ EntropyBand Q e o d F X' Y' ∧
            ro_positive Q e o X' ∧
            (∃ p q v w, am_mul Q e o T X' p ∧ am_mul Q e o S Y' q ∧
              am_mul Q e o h a v ∧ am_mul Q e o h b w ∧ IntrinsicSum Q g v p ∧
              IntrinsicSum Q q w g ∧ ro_less Q e o q g ∧ ro_less Q e o g p) ∧
            (∀ t v, EntropyBand Q e o A N t v ↔
              ∃ x y i j, EntropyBand Q e o d F x y ∧ EntropyBand Q e o B R i j ∧
                IntrinsicSum Q x i t ∧ IntrinsicSum Q y j v) ∧
            (∀ t v x y, EntropyBand Q e o A N t v → EntropyBand Q e o B R x y → ro_less Q e o x v) ∧
            ((∀ m, rc_count Q e o m →
                ∃ l u z t, EntropyBand Q e o A N l u ∧ IntrinsicSum Q l z u ∧
                  am_mul Q e o m z t ∧ ro_less Q e o t e) →
              (∀ m, rc_count Q e o m →
                ∃ l u z t, EntropyBand Q e o d F l u ∧ IntrinsicSum Q l z u ∧
                  am_mul Q e o m z t ∧ ro_less Q e o t e) ∧
              ∀ a b x y, rc_count Q e o a → rc_count Q e o b → rc_count Q e o x →
                rc_count Q e o y → ¬ SameRow Q b o → ¬ SameRow Q y o →
                am_mul Q e o a T b → am_mul Q e o x S y →
                ∃ i j p q, EntropyBand Q e o B R i j ∧ EntropyBand Q e o A N p q ∧
                  ro_less Q e o j p)) ∧
      ∃ c T S x W p q A G N y z i j B H R, IntrinsicSum Q s e c ∧
        am_mul Q e o s T e ∧ am_mul Q e o c S e ∧ ro_positive Q e o S ∧ ro_less Q e o S T ∧
        ModeGeometry Q e o K L r s T x W p q A G N ∧ ModeGeometry Q e o K L r s S y z i j B H R ∧
        (∃ a b l u g, RadialBand Q e o N a b ∧ am_mul Q e o o a l ∧ SameRow Q l o ∧
          am_mul Q e o T b u ∧ am_mul Q e o T A g ∧ ro_positive Q e o g ∧
          ∀ z c, EndpointTrial Q e o T o l u z c g ↔ SameRow Q z A ∧ SameRow Q c e) ∧
        (∃ a b l u, EntropyBand Q e o B R a b ∧ EntropyBand Q e o A N l u ∧ ro_less Q e o b l) ∧
        ∃ h d U V g F a b l u J Z Y X₁ X₂,
          IntrinsicSum Q S h T ∧ IntrinsicSum Q B d A ∧ am_mul Q e o T A U ∧
          am_mul Q e o S B V ∧ IntrinsicSum Q V g U ∧ ro_positive Q e o g ∧
          am_mul Q e o F R N ∧ RadialBand Q e o F a b ∧ am_mul Q e o S a l ∧ am_mul Q e o T b u ∧
          (∀ z c, EndpointTrial Q e o T S l u z c g ↔ SameRow Q z d ∧ SameRow Q c e) ∧
          IntrinsicSum Q h h Z ∧ IntrinsicSum Q g Z J ∧ ro_positive Q e o J ∧
          EntropyBand Q e o d Y X₁ X₂ ∧ am_mul Q e o T X₁ J ∧ am_mul Q e o S X₂ J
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
  exact ⟨r,s,k,two,three,five,thermal_origin_pair w k' l' two three,
    fun _ _ _ ca cb nb bd low => thermal_law_sample w k' l' two three five ca cb nb bd low,
    fun _ _ _ _ _ _ _ _ pair pt pp pq => thermal_origin_calibration w k' l' two three pair pt pp pq,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fst snd pt ps pp pq lt =>
      thermal_finite_laws w k' l' two three fst snd pt ps pp pq lt,
    thermal_law_example w k' l' two three five⟩

#print axioms thermal_energy_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
