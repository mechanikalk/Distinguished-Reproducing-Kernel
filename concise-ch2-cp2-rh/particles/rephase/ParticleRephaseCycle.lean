import ParticleRephaseOrder
import ParticleRephaseMotion
import ParticleRephaseCommute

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

/-- Pull an arbitrary neighboring pair back to the symmetric
    representative. The critical gap still fixes the unique live
    scale in all three orders, regardless of the chosen phase. -/
theorem particle_rephase_cycle (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (ph : PowerSpace Q e o K r H')
    (pi : PowerSpace Q e o K r I') (pj : PowerSpace Q e o K r J')
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (chosen : CyclicAxis Q e o r t K x y z R' T' C')
    (orbit : ∃ a b U', am_star Q e o a b ∧ am_mul Q e o a b e ∧
      TableAction K U' ∧ TableAction L U' ∧ MotionGain Q e o U' F' a ∧
      MotionGain Q e o U' G' b ∧ SectionMove U' H' C') :
    let returns := fun (d : X) (H' I' J' : X → X → Prop) =>
      ∀ x u p, AreaOutput Q e o f (SectionScale Q e o d I') x u → AreaOutput Q e o f (SectionScale Q e o d H') u p →
        AreaOutput Q e o f (SectionScale Q e o d J') x p
    (∀ H' I' J', CyclicAxis Q e o r t K x y z R' T' H' →
      PowerSpace Q e o K r I' → PowerSpace Q e o K r J' →
      SectionMove R' I' H' → SectionMove R' J' I' → SectionMove R' H' J' →
      ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      ∀ u, Aligned Q e u → ¬ SameRow Q u o →
        (returns u H' I' J' ↔ SameRow Q u s) ∧
        (returns u I' J' H' ↔ SameRow Q u s) ∧
        (returns u J' H' I' ↔ SameRow Q u s)) →
    ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧ am_mul Q e o s Z e ∧
      ∀ u, Aligned Q e u → ¬ SameRow Q u o →
        (returns u H' I' J' ↔ SameRow Q u s) ∧
        (returns u I' J' H' ↔ SameRow Q u s) ∧
        (returns u J' H' I' ↔ SameRow Q u s) := by
  intro returns old
  obtain ⟨c,d,U',_,cd,ku,lu,fu,gu,hc⟩ := orbit
  have area : ∀ x y u v d, U' x u → U' y v → wa Q e f o x y d → wa Q e f o u v d :=
    fun _ _ _ _ _ => particle_closure_area w first second fu gu cd
  have inv := hs_action_reverse ku
  have rev := hs_action_reverse lu
  have space := particle_power_space w kc lp r
  obtain ⟨D',pd,moveD⟩ := particle_space_pull space inv rev pi
  obtain ⟨E',pe,moveE⟩ := particle_space_pull space inv rev pj
  have ch : SectionMove (Reverse U') C' H' := fun {_ _} vu z => (hc vu z).symm
  have di : SectionMove (Reverse U') D' I' := fun {_ _} xy z => moveD _ _ z xy
  have ej : SectionMove (Reverse U') E' J' := fun {_ _} xy z => moveE _ _ z xy
  have id' : SectionMove U' I' D' := fun {_ _} xy z => (di xy z).symm
  have je : SectionMove U' J' E' := fun {_ _} xy z => (ej xy z).symm
  have fi : MotionGain Q e o (Reverse U') F' d := particle_rephase_reverse w cd fu
  have gi : MotionGain Q e o (Reverse U') G' c := particle_rephase_reverse w (am_reverse w cd) gu
  have dc : SectionMove R' D' C' :=
    particle_rephase_neighbor w kc pair first second fr gr fi gi kr inv ph ch di ih
  have ed : SectionMove R' E' D' :=
    particle_rephase_neighbor w kc pair first second fr gr fi gi kr inv pi di ej ji
  have ce : SectionMove R' C' E' :=
    particle_rephase_neighbor w kc pair first second fr gr fi gi kr inv pj ej ch hj
  exact particle_rephase_law w kc lp ku area hc id' je (old C' D' E' chosen pd pe dc ed ce)

#print axioms particle_rephase_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
