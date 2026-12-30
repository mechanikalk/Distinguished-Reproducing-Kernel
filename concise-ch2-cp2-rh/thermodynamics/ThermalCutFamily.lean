import ThermalCutFinite
import ThermalCutUnbounded
import ThermalExact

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

/-- All three regimes on the same measured interval family.
    The existence test has no amplitude decay premise. -/
theorem thermal_cut_family (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) (bn : IntrinsicSum Q b b n)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G u) (rw : am_mul Q e o r W u) :
    ∃ t h, ro_positive Q e o t ∧ am_mul Q e o a t b ∧
      (∀ t', am_mul Q e o a t' b ↔ SameRow Q t' t) ∧ IntrinsicSum Q t t h ∧
      (SameRow Q a n ↔ SameRow Q h e) ∧
      (ro_less Q e o n a ↔ ro_less Q e o h e) ∧ (ro_less Q e o a n ↔ ro_less Q e o e h) ∧
      ((∃ Z, ShellTotal Q e o K L a b G W Z) ↔ ro_less Q e o h e) ∧
      ((∃ Z, ShellTotal Q e o K L a b G W Z) ↔ AmplitudeDecay Q e o K L a b) ∧
      (ro_less Q e o h e → ∃ Y B Z, ModeReading Q e o K L a b Y B Z ∧ ro_positive Q e o Z ∧
        ∀ c, ShellTotal Q e o K L a b G W c ↔ SameRow Q c Z) ∧
      ((SameRow Q h e ∨ ro_less Q e o e h) →
        ∀ T : X → X → X → X → Prop, ChannelCoverage Q e o K L a b T →
          ChannelComposition Q e o K L a b T → ChannelWindow Q e o K L a b G W T →
          ∃ A, ro_positive Q e o A ∧
            (∀ i z d B C h, K i i z → K z z d → ShellLossAt Q e o K L a b T z B →
              ShellLossAt Q e o K L a b T d C → IntrinsicSum Q B A h → ro_less Q e o h C) ∧
            ∀ Z, (∀ B, EmittedLoss Q e o K L a b T B → RadialLe Q e o B Z) →
              ∃ c, IntrinsicSum Q c A Z ∧ ro_less Q e o c Z ∧
                ∀ B, EmittedLoss Q e o K L a b T B → RadialLe Q e o B c) ∧
      (ro_less Q e o e h → ∀ T : X → X → X → X → Prop, ChannelCoverage Q e o K L a b T →
        ChannelWindow Q e o K L a b G W T → ∀ m, ro_positive Q e o m →
          ∃ A, EmittedLoss Q e o K L a b T A ∧ ro_less Q e o m A) := by
  obtain ⟨t,h,pt,at',only,tt,eq,lt,gt⟩ := thermal_ratio_unit w ca cb na nb bn
  have criterion : (∃ Z, ShellTotal Q e o K L a b G W Z) ↔ ro_less Q e o n a := by
    constructor
    · rintro ⟨Z,total⟩
      rcases ro_total w (rc_self w ca) (rc_self w (count_add w cb cb bn)) with same|hot|low
      · exact False.elim (thermal_cut_exclude w k' l' ca cb na nb bn
          (.inl same) two three eu sg rw Z total)
      · exact False.elim (thermal_cut_exclude w k' l' ca cb na nb bn
          (.inr hot) two three eu sg rw Z total)
      exact low
    intro low
    obtain ⟨_,_,Z,_,_,identify⟩ := thermal_cut_finite w k' l' ca cb nb bn low two three eu sg rw
    exact ⟨Z,(identify Z).mpr am_refl⟩
  obtain ⟨_,_,_,_,_,_,_,bb,cut,_⟩ := thermal_temperature w k' l' ca cb na nb
  have count := (an_group w).single bn bb
  have match' : ro_less Q e o n a ↔ AmplitudeDecay Q e o K L a b :=
    ⟨fun low => cut.mpr (ro_lt_rows w low count am_refl),
     fun decay => ro_lt_rows w (cut.mp decay) (am_rev count) am_refl⟩
  refine ⟨t,h,pt,at',only,tt,eq,lt,gt,criterion.trans lt,criterion.trans match',
    fun he => thermal_cut_finite w k' l' ca cb nb bn (lt.mpr he) two three eu sg rw,?_,?_⟩
  · intro hot T cover law win
    have alt : SameRow Q a n ∨ ro_less Q e o a n :=
      hot.elim (fun he => .inl (eq.mpr he)) (fun eh => .inr (gt.mpr eh))
    exact thermal_cut_descent w k' l' ca cb na nb bn alt two three eu sg rw cover law win
  intro eh T cover win
  exact thermal_cut_unbounded w k' l' ca cb nb bn (gt.mpr eh) two three eu sg rw cover win

#print axioms thermal_cut_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
