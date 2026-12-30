import ParticleTripodTest
import ParticleTripodExchange
import ParticleTripodSplit
import ParticleTripodOrthogonal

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

/-- Solve all the tests on a common section. Both directions are
    for the entire graph, with the same frame and motion. -/
theorem particle_tripod_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (six : IntrinsicSum Q t t s)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (read : ∀ H' a b, PowerSpace Q e o K r H' → ColumnPair Q e o K r H' D' a →
      CyclicMean Q e o t x y z H' b → am_mul Q e o s a b)
    (pd : PowerSpace Q e o K r D') (fg : SectionProduct Q e o F' G' D')
    (fix : SectionMove R' D' D')
    (ck : TableAction K R') (cl : TableAction L R')
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ef : T' e f) (swap : ∀ x y, T' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b))
    (rev : ReverseReading K L Z') (cells : ∀ x y, Z' x y → K x y e ∧ L x y e) (pin : Z' e f) :
    ∀ H', CyclicAxis Q e o r t K x y z R' T' H' ↔
      PowerSpace Q e o K r H' ∧ ∃ c, PlaneFit Q e o H' (BlockTwo Q e o f) c e c o ∧
        ∃ C, am_star Q e o c C ∧ IntrinsicSum Q c C o ∧
          ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e := by
  intro H'
  constructor
  · rintro ⟨ph,unit,fixed,split,I',pi,move,zero⟩
    obtain ⟨c,rc,fit⟩ := particle_tripod_form w kc two three mixed ef ph unit fixed
    have partner := (particle_tripod_split w kc lp two three four neg rev cells pin ph rc fit).mp split
    obtain ⟨C,star,skew⟩ := (particle_tripod_partner w kc lp two three neg rev cells pin ph rc fit).mp partner
    exact ⟨ph,c,fit,C,star,skew,(particle_tripod_orthogonal w kc lp two three neg mn fr gr aa bb
      first second six all read pd fg fix ph rc fit unit pi ck move star).mp zero⟩
  rintro ⟨ph,c,fit,C,star,skew,norm⟩
  have rc := am_star_axis w star
  have unit := (mixed H' c e c ph rc am_unit rc fit e).mpr am_refl
  obtain ⟨I',pi,pull⟩ := particle_space_pull (particle_power_space w kc lp r) ck cl ph
  have move : SectionMove R' I' H' := fun {_ _} uv d => pull _ _ d uv
  exact ⟨ph,unit,particle_tripod_exchange w kc two three first second swap ph rc fit,
    (particle_tripod_split w kc lp two three four neg rev cells pin ph rc fit).mpr
      ((particle_tripod_partner w kc lp two three neg rev cells pin ph rc fit).mpr ⟨C,star,skew⟩),
    I',pi,move,(particle_tripod_orthogonal w kc lp two three neg mn fr gr aa bb
      first second six all read pd fg fix ph rc fit unit pi ck move star).mpr norm⟩

#print axioms particle_tripod_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
