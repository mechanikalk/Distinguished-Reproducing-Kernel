import ParticleCyclicBasis
import ParticleCyclicChoose
import ParticleCyclicMixed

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

/-- Both comparisons use the same positions, unit and mixed product. -/
theorem particle_cyclic_group (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (mm : am_mul Q e o m m n) (nn : am_mul Q e o n n m) (prod : am_mul Q e o m n e) (td : am_mul Q e o t d e)
    (row : BlockTwo Q e o f x e e e o) (left : BlockTwo Q e o f y m e n o)
    (right : BlockTwo Q e o f z n e m o)
    (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (pb : PowerSpace Q e o K r B') (bx : B' x e) (by' : B' y e) (bz : B' z e)
    (no : ∀ T', TableAction K T' → PreservesDiagonal Q e o t K T' →
      ∃ q, ∀ H', PowerSpace Q e o K r H' → MotionGain Q e o T' H' q) :
    CycleReading Q e o K r R' B' (CyclicMean Q e o t x y z) ∧
    (∀ F, CycleReading Q e o K r R' B' F →
      (∀ H' a, PowerSpace Q e o K r H' → (F H' a ↔ CyclicMean Q e o t x y z H' a)) ∧
      ¬ (∀ T' H' I' a, TableAction K T' → TableAction L T' →
        PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
        SectionMove T' H' I' → F H' a → F I' a)) ∧
    (∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j) ∧
    (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      ∃ H', PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
        ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J') ∧
    (∀ H', PowerSpace Q e o K r H' →
      (SectionMove R' H' H' ↔ ∃ a, Aligned Q e a ∧ Equivalent H' (SectionScale Q e o a B'))) ∧
    (∃ U' V' W', PowerSpace Q e o K r U' ∧ PowerSpace Q e o K r V' ∧ PowerSpace Q e o K r W' ∧
      U' x e ∧ U' y o ∧ U' z o ∧ V' x o ∧ V' y e ∧ V' z o ∧ W' x o ∧ W' y o ∧ W' z e ∧
      CyclicMean Q e o t x y z U' d ∧ CyclicMean Q e o t x y z V' d ∧
      CyclicMean Q e o t x y z W' d ∧
      PlaneFit Q e o U' (BlockTwo Q e o f) d d d o ∧
      SectionMove R' U' V' ∧ SectionMove R' V' W' ∧ SectionMove R' W' U' ∧
      (¬ ∃ a, SectionRatio Q e o U' V' a) ∧ (¬ ∃ a, SectionRatio Q e o V' W' a) ∧
      (¬ ∃ a, SectionRatio Q e o W' U' a) ∧
      (¬ ∃ q, CensusGain Q e o K R' S' U' q) ∧
      (¬ ∃ q, CensusGain Q e o K R' S' V' q) ∧
      (¬ ∃ q, CensusGain Q e o K R' S' W' q) ∧
      Equivalent (SectionAdd Q U' (SectionAdd Q V' W')) B' ∧
      (∀ F' u v, R' u v → ∀ h j,
        (OuterReading Q e o F' U' h u j ↔ OuterReading Q e o F' V' h v j) ∧
        (OuterReading Q e o F' V' h u j ↔ OuterReading Q e o F' W' h v j) ∧
        (OuterReading Q e o F' W' h u j ↔ OuterReading Q e o F' U' h v j)) ∧
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        let H' := SectionAdd Q (SectionScale Q e o a U')
          (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
        PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
        ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J')) ∧
    ¬ PreservesDiagonal Q e o t K R' ∧ ¬ PreservesDiagonal Q e o t K S' := by
  have unique := particle_cyclic_unique w kc two three neg mn mm nn prod td row left right
  obtain ⟨test,forced⟩ := particle_cyclic_choose w kc lp two three neg ck dk cl back xy xz unique pb bx by' bz
  have mixed := particle_cyclic_mixed w two three neg mn row left right test.2.1
  obtain ⟨iso,fixed,⟨U',V',W',pu,pv,pw,ux,uy,uz,vx,vy,vz,wx,wy,wz,rest⟩,fail⟩ :=
    particle_cyclic_basis w kc lp two three neg mn mm nn prod td row left right ck dk cl back xy xz pb bx by' bz no
  obtain ⟨cu,cv,cw⟩ := particle_cyclic_values w td ux uy uz vx vy vz wx wy wz
  exact ⟨test,forced,mixed,iso,fixed,
    ⟨U',V',W',pu,pv,pw,ux,uy,uz,vx,vy,vz,wx,wy,wz,cu,cv,cw,rest⟩,fail⟩

#print axioms particle_cyclic_group
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
