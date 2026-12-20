import RHPolarSelection
import ThermalLogExample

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

/-- The measured intervals compose exactly and admit arbitrary
    count precision on both modes together. Their common translate
    has a zero origin and strictly positive cold readings. -/
theorem thermal_logarithm (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := ∃ r s k, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
      EntropyBand Q e o o e o o ∧
      (∀ H A R, RadialCell Q e o H A R →
        ∃ h q r, RadialCell Q e o h q r ∧ am_mul Q e o h h H ∧
          ∀ v, ro_positive Q e o v → am_mul Q e o v v H → SameRow Q v h) ∧
      (∀ h k H l u, (∃ x, hs_pair Q e o true e x e x h) →
        (∃ y, hs_pair Q e o true e y e y k) → am_mul Q e o h k H →
        (RadialBand Q e o H l u ↔
          ∃ a b c d, RadialBand Q e o h a b ∧ RadialBand Q e o k c d ∧
            IntrinsicSum Q a c l ∧ IntrinsicSum Q b d u)) ∧
      (∀ H l u a b, RadialBand Q e o H l u → RadialBand Q e o H a b → RadialLe Q e o l b) ∧
      (∀ A N l u a b, EntropyBand Q e o A N l u → EntropyBand Q e o A N a b →
        RadialLe Q e o l b) ∧
      (∀ F : X → X → Prop,
        (∀ h k H x, (∃ y, hs_pair Q e o true e y e y h) →
          (∃ y, hs_pair Q e o true e y e y k) → am_mul Q e o h k H → F H x →
          ∃ a b, F h a ∧ F k b ∧ IntrinsicSum Q a b x) →
        ((∀ H q r x, RadialCell Q e o H q r → F H x →
          RadialLe Q e o q x ∧ RadialLe Q e o x r) ↔
        ∀ H l u x, RadialBand Q e o H l u → F H x →
          RadialLe Q e o l x ∧ RadialLe Q e o x u)) ∧
      (∀ a b d, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q b o →
        IntrinsicSum Q b b d → ro_less Q e o d a →
        ∃ T x W p q A G N c, am_mul Q e o a T b ∧
          ModeGeometry Q e o K L r s T x W p q A G N ∧ ro_positive Q e o A ∧
          (∃ y, hs_pair Q e o true e y e y N) ∧
          am_mul Q e o s a c ∧ rc_count Q e o c ∧ ro_less Q e o N c ∧
          ∀ m, rc_count Q e o m →
            (∃ l u d v, RadialBand Q e o N l u ∧ IntrinsicSum Q l d u ∧
              am_mul Q e o m d v ∧ ro_less Q e o v e) ∧
            (∃ l u d v, EntropyBand Q e o A N l u ∧ IntrinsicSum Q l d u ∧
              am_mul Q e o m d v ∧ ro_less Q e o v e) ∧
            ∀ x y d v, IntrinsicSum Q x d y → am_mul Q e o m d v →
              (∀ l u, EntropyBand Q e o A N l u → RadialLe Q e o l x) →
              (∀ l u, EntropyBand Q e o A N l u → RadialLe Q e o y u) → ro_less Q e o v e) ∧
      (∀ m b, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o b → ¬ SameRow Q b o →
        ∃ d g I c, IntrinsicSum Q b b d ∧ am_mul Q e o m k g ∧ IntrinsicSum Q e g I ∧
          am_mul Q e o I d c ∧ rc_count Q e o c ∧ ro_less Q e o d c ∧
          (∃ a, rc_count Q e o a ∧ ro_less Q e o c a) ∧
          ∀ a, rc_count Q e o a → (SameRow Q c a ∨ ro_less Q e o c a) →
            ∃ T x W p q A G N l u v, am_mul Q e o a T b ∧
              ModeGeometry Q e o K L r s T x W p q A G N ∧
              EntropyBand Q e o A N l u ∧ ro_positive Q e o l ∧
              am_mul Q e o m u v ∧ ro_less Q e o v e) ∧
      ∃ T x W p q A G N, am_mul Q e o s T e ∧
        ModeGeometry Q e o K L r s T x W p q A G N ∧ ro_positive Q e o A ∧
        ∀ m, rc_count Q e o m →
          ∃ l u d v, EntropyBand Q e o A N l u ∧ IntrinsicSum Q l d u ∧
            am_mul Q e o m d v ∧ ro_less Q e o v e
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
  have cr := rc_succ (count_one w) two
  have ck := count_add w cr (rc_succ cr three) five
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pk := ro_rise w pr.1 (ro_rise w pr.1 (ro_unit w) three) five
  exact ⟨r,s,k,two,three,five,thermal_entropy_origin w,
    fun _ _ _ cell => thermal_bisect_shell w k' l' cell,
    fun _ _ _ _ _ hx ky hk => thermal_band_add w hx ky hk,
    fun _ _ _ _ _ one next => thermal_band_overlap w one next,
    fun _ _ _ _ _ _ one next => thermal_entropy_overlap w one next,
    thermal_scalar_test w,
    fun _ _ _ ca cb nb bd low => thermal_log_modes w k' l' two three five ca cb nb bd low,
    fun _ _ cm nm cb nb => thermal_entropy_cold w k' l' two three five ck pk cm nm cb nb,
    thermal_log_example w k' l' two three five⟩

#print axioms thermal_logarithm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
