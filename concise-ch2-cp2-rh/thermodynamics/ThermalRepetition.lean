import RHPolarSelection
import ThermalResponseExample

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

/-- Every positive reading fixes its entire response to an increase
    of the amplitude count. Compare any two measured outputs by a
    finite signed change of ratio, on the same scalar axis. -/
theorem thermal_repetition (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := ∃ r s, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
      (∀ a b d, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q b o →
        IntrinsicSum Q b b d → ro_less Q e o d a →
        ∃ T Y B Z x W E N U, am_mul Q e o a T b ∧ ro_positive Q e o T ∧
          (∃ t, IntrinsicSum Q T T t ∧ ro_less Q e o t e) ∧
          ModeReading Q e o K L a b Y B Z ∧
          (∀ y b' z, ModeReading Q e o K L a b y b' z ↔
            SameRow Q y Y ∧ SameRow Q b' B ∧ SameRow Q z Z) ∧
          ro_positive Q e o Y ∧ ro_positive Q e o B ∧ ro_positive Q e o Z ∧
          am_mul Q e o Y B Z ∧ IntrinsicSum Q Z B Y ∧
          ro_positive Q e o x ∧ ro_positive Q e o W ∧ ChannelPair Q e o r s T Y B x W U ∧
          IntrinsicSum Q x W E ∧ am_mul Q e o x W N ∧ am_mul Q e o T E U ∧
          ro_positive Q e o E ∧ ro_positive Q e o N ∧ ro_positive Q e o U ∧
          (∃ t z, IntrinsicSum Q Y B t ∧ am_mul Q e o r U z ∧ am_mul Q e o s t z) ∧
          (∃ j k l m p, am_mul Q e o T T j ∧ am_mul Q e o r r k ∧ am_mul Q e o s s l ∧
              am_mul Q e o j N m ∧ am_mul Q e o k m p ∧ am_mul Q e o l Z p) ∧
          ∃ g h t, am_mul Q e o s r g ∧ am_mul Q e o g Z h ∧
            IntrinsicSum Q e N t ∧ IntrinsicSum Q E h t ∧
            (∀ c, rc_count Q e o c → ∃ d v, IntrinsicSum Q a c d ∧ am_mul Q e o a v c ∧
                  ∃ y b' z R, ModeReading Q e o K L d b y b' z ∧ ro_positive Q e o z ∧
                  (∀ U V t, ModeReading Q e o K L d b U V t → SameRow Q t z) ∧
                  am_mul Q e o R z Z ∧ (∀ G, am_mul Q e o G z Z ↔ SameRow Q G R) ∧
                  ShiftFit Q e o v E N R) ∧
            ∃ u v y₁ b₁ z₁ y₂ b₂ z₂ R S, IntrinsicSum Q a a u ∧ IntrinsicSum Q a u v ∧
              ModeReading Q e o K L u b y₁ b₁ z₁ ∧ ModeReading Q e o K L v b y₂ b₂ z₂ ∧
              ro_positive Q e o z₁ ∧ ro_positive Q e o z₂ ∧
              am_mul Q e o R z₁ Z ∧ am_mul Q e o S z₂ Z ∧
              ShiftFit Q e o e E N R ∧ ShiftFit Q e o r E N S ∧
              (∀ i j, ShiftFit Q e o e i j R ∧ ShiftFit Q e o r i j S ↔
                SameRow Q i E ∧ SameRow Q j N) ∧
              ∀ i j, (ShiftFit Q e o e i j R ∧ ∃ z, IntrinsicSum Q e j z ∧ IntrinsicSum Q i h z) ↔
                SameRow Q i E ∧ SameRow Q j N) ∧
      (∀ T Y B x W U S y b X₁ X₂ V,
        ro_positive Q e o Y → ro_positive Q e o B → ro_positive Q e o x → ro_positive Q e o W →
        ChannelPair Q e o r s T Y B x W U →
        ro_positive Q e o y → ro_positive Q e o b → ro_positive Q e o X₁ → ro_positive Q e o X₂ →
        ChannelPair Q e o r s S y b X₁ X₂ V →
        (SameRow Q T S ↔ SameRow Q U V) ∧ (ro_less Q e o T S ↔ ro_less Q e o U V) ∧
        ∃ h j H, am_mul Q e o x X₁ h ∧ am_mul Q e o W X₂ j ∧ IntrinsicSum Q h j H ∧
          ro_positive Q e o H ∧ ∀ d, IntrinsicSum Q T d S →
            ∃ g, am_mul Q e o H d g ∧ IntrinsicSum Q U g V) ∧
      ∃ d T Y B Z x W E N U S y b z X₁ X₂ A C V, IntrinsicSum Q s e d ∧
        am_mul Q e o s T e ∧ am_mul Q e o d S e ∧
        ModeReading Q e o K L s e Y B Z ∧ ModeReading Q e o K L d e y b z ∧
        ChannelPair Q e o r s T Y B x W U ∧ ChannelPair Q e o r s S y b X₁ X₂ V ∧
        IntrinsicSum Q x W E ∧ am_mul Q e o x W N ∧ am_mul Q e o T E U ∧
        IntrinsicSum Q X₁ X₂ A ∧ am_mul Q e o X₁ X₂ C ∧ am_mul Q e o S A V ∧
        ro_positive Q e o S ∧ ro_positive Q e o V ∧
        ro_less Q e o S T ∧ ro_less Q e o V U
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
  exact ⟨r,s,two,three,
    fun _ _ _ ca cb nb bd low => thermal_response w k' l' two three ca cb nb bd low,
    fun _ _ _ _ _ _ _ _ _ _ _ _ py pb px pw fst py' pb' px' pw' snd =>
      thermal_secant w two py pb px pw fst py' pb' px' pw' snd,
    thermal_response_example w k' l' two three⟩

#print axioms thermal_repetition
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
