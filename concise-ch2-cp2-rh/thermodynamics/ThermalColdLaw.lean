import ThermalColdEndpoint
import ThermalColdEntropyTest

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

/-- The normalized mode entropy at zero is pinned to zero.
    Positive scalar modes approach that interval at every scalar
    precision. Separately, the retained contacts never attain it
    at a positive count and approach it to every count precision. -/
theorem thermal_cold_law (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r s k c, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
        am_mul Q e o r r c ∧ rc_count Q e o e ∧ (¬ SameRow Q e o) ∧ ro_positive Q e o e ∧
        (∀ x, RadialLe Q e o x x) ∧
        ModeGeometry Q e o K L r s o e e o o o o e ∧ EntropyBand Q e o o e o o ∧
        (∀ T x W p q A G N, ModeGeometry Q e o K L r s T x W p q A G N → SameRow Q T o →
          SameRow Q p o ∧ SameRow Q q o ∧ SameRow Q A o ∧ SameRow Q N e ∧
          EntropyBand Q e o A N o o ∧
          (∀ i j, EntropyBand Q e o A N i j → RadialLe Q e o i o ∧ RadialLe Q e o o j) ∧
          ∀ a, (∀ i j, EntropyBand Q e o A N i j → RadialLe Q e o i a ∧ RadialLe Q e o a j) ↔
            SameRow Q a o) ∧
        (∀ p, ro_positive Q e o p →
          ∃ T x W q A G N, ro_positive Q e o T ∧ ModeGeometry Q e o K L r s T x W p q A G N) ∧
        (∀ d, ro_positive Q e o d →
          ∃ T x W p q A G N, ro_positive Q e o T ∧ ro_less Q e o T d ∧
            ModeGeometry Q e o K L r s T x W p q A G N ∧ am_mul Q e o c p d ∧
            ∀ S y z i j B H R, ModeGeometry Q e o K L r s S y z i j B H R →
              ro_positive Q e o S → RadialLe Q e o S T →
              ∃ l u, EntropyBand Q e o B R l u ∧ IntrinsicSum Q B B u ∧
                ro_less Q e o S i ∧ ro_less Q e o i l ∧ RadialLe Q e o l u ∧ ro_less Q e o u d ∧
                ∀ a b, EntropyBand Q e o B R a b → ro_less Q e o a d ∧ ro_less Q e o S b) ∧
        (∀ n, rc_count Q e o n → ¬ SameRow Q n o →
          (∃ T p A N, ContactModes Q e o K L r s n T p A N) ∧
          ∀ T p A N, ContactModes Q e o K L r s n T p A N →
            ro_positive Q e o T ∧ ro_less Q e o T p ∧
            (∀ i j, EntropyBand Q e o A N i j → ro_less Q e o p j) ∧
            ∃ m l u v, rc_count Q e o m ∧ RadialLe Q e o n m ∧ am_mul Q e o m p e ∧
              EntropyBand Q e o A N l u ∧ IntrinsicSum Q A A u ∧ ro_less Q e o p l ∧
              RadialLe Q e o l u ∧ ro_less Q e o u v ∧ am_mul Q e o c p v) ∧
        (∀ g, rc_count Q e o g → ¬ SameRow Q g o →
          ∃ B n, am_mul Q e o g c B ∧ IntrinsicSum Q B e n ∧ rc_count Q e o n ∧ ¬ SameRow Q n o ∧
            ∀ j, rc_count Q e o j → RadialLe Q e o n j →
              (∃ T p A N, ContactModes Q e o K L r s j T p A N) ∧
              ∀ T p A N, ContactModes Q e o K L r s j T p A N →
                ∃ l u v, EntropyBand Q e o A N l u ∧ IntrinsicSum Q A A u ∧
                  ro_positive Q e o T ∧ ro_less Q e o T p ∧ ro_less Q e o p l ∧
                  RadialLe Q e o l u ∧ am_mul Q e o g u v ∧ ro_less Q e o v e) ∧
        ((∀ g, ro_positive Q e o g → ∃ n T p A N l u v, ¬ SameRow Q n o ∧
          ContactModes Q e o K L r s n T p A N ∧ EntropyBand Q e o A N l u ∧
          am_mul Q e o g u v ∧ ro_less Q e o v e) ↔
        ∀ g, ro_positive Q e o g → ∃ i, rc_count Q e o i ∧ ro_less Q e o g i)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨s,three⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨k,five⟩ := (an_group w).reversible.toProbeSum.total r s
  obtain ⟨c,four,_⟩ := am_total w (am_star_axis w (rc_self w (rc_succ (count_one w) two))) r
  have zero := thermal_origin_pair w kc lp two three
  have endpoint := thermal_cold_endpoint w two three zero zero am_refl
  exact ⟨r,s,k,c,two,three,five,four,count_one w,am_one_live w,ro_unit w,
    fun _ => thermal_le_same w am_refl,zero,endpoint.2.2.2.2.1,fun _ _ _ _ _ _ _ _ => thermal_cold_endpoint w two three zero,
    fun _ => thermal_scalar_modes w kc lp two three,thermal_cold_control w kc lp two three four,
    fun _ cn nn => ⟨thermal_cold_reading w ee kc lp two three five cn nn,
      fun _ _ _ _ => thermal_cold_read w ee kc lp two three five four nn⟩,
    thermal_cold_tail w ee kc lp two three five four,
    thermal_cold_entropy_iff w ee kc lp two three five four⟩

#print axioms thermal_cold_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
