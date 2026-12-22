import ParticleCyclicNecessary
import ParticleCyclicScalar

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The comparison uses no probe points or averaging formula. Test
    single-valued row readings on all quadratics for linearity, transport
    and agreement with the existing unit on the invariant product. -/
def CycleReading (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (r : X) (R' B' : X → X → Prop)
    (F : (X → X → Prop) → X → Prop) : Prop :=
  F B' e ∧
  (∀ H', PowerSpace Q e o K r H' → ∃ a, Aligned Q e a ∧ ∀ b, F H' b ↔ SameRow Q b a) ∧
  (∀ H' s a b, PowerSpace Q e o K r H' → am_mul Q e o s a b →
    F H' a → F (SectionScale Q e o s H') b) ∧
  (∀ H' I' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
    F H' a → F I' b → IntrinsicSum Q a b c → F (SectionAdd Q H' I') c) ∧
  ∀ H' I' a, PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
    SectionMove R' H' I' → F H' a → F I' a

/-- The cycle selects the mean under the stated tests. Enlarging
    invariance to every shared motion is incompatible with the unit. -/
theorem particle_cyclic_choose (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pb : PowerSpace Q e o K r B') (bx : B' x e) (by' : B' y e) (bz : B' z e) :
    CycleReading Q e o K r R' B' (CyclicMean Q e o t x y z) ∧
    (∀ F, CycleReading Q e o K r R' B' F →
      (∀ H' a, PowerSpace Q e o K r H' → (F H' a ↔ CyclicMean Q e o t x y z H' a)) ∧
      ¬ (∀ T' H' I' a, TableAction K T' → TableAction L T' →
        PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
        SectionMove T' H' I' → F H' a → F I' a)) := by
  obtain ⟨total,stable,unit,scale,add⟩ := particle_cyclic_mean w kc lp two three neg ck dk back xy xz
  refine ⟨⟨unit B' bx by' bz,total,fun _ _ _ _ _ ab h => scale _ _ _ _ h ab,
    fun _ _ _ _ _ _ _ => add _ _ _ _ _,fun _ _ _ _ pi act => (stable _ _ pi act _).mp⟩,?_⟩
  rintro F ⟨one,dom,mul,plus,keep⟩
  have single : ∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b := by
    intro H' a b ph ha hb
    obtain ⟨c,_,eq⟩ := dom H' ph
    exact am_trans ((eq a).mp ha) (am_rev ((eq b).mp hb))
  have need := particle_cyclic_necessary w kc lp two three neg ck dk cl back xy xz unique pb bx by' bz
    F one single mul plus keep
  refine ⟨?_,fun all => am_one_live w (particle_cyclic_scalar w kc lp two F single mul all B' e pb one)⟩
  intro H' a ph
  obtain ⟨b,_,rep⟩ := dom H' ph
  obtain ⟨c,_,row⟩ := total H' ph
  have bc := (row b).mp (need _ _ ph ((rep b).mpr am_refl))
  exact ⟨need _ _ ph,fun h => (rep a).mpr (am_trans ((row a).mp h) (am_rev bc))⟩

#print axioms CycleReading
#print axioms particle_cyclic_choose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
