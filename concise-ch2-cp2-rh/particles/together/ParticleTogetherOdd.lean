import ParticleTogetherTest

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

variable {A' B' C' D' E' U' V' W' : X → X → Prop}

variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Reversing both inputs simultaneously changes the sign of the
    output. The first and second degrees come from the coupling test. -/
theorem particle_together_odd (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (neg : IntrinsicSum Q e g o)
    (c : Coupling Q e o t K Φ)
    (xu : IntrinsicSum Q x u o) (yv : IntrinsicSum Q y v o)
    (xy : Φ x y a) (uv : Φ u v b) : IntrinsicSum Q a b o := by
  have gg := sign_unit w neg
  have rg := ad_axis w gg
  have pow := rpow_succ (rpow_succ (rpow_one w rg) two gg) three (am_one_right w rg)
  have gain := particle_alternating_order w kc lp two three select c
    g (am_mul Q e o g) ⟨g,an_self w neg,gg⟩ (fun _ _ => Iff.rfl) g pow
  exact (an_left w neg).mp (gain x y u v a b (sign_mul w neg xu) (sign_mul w neg yv) xy uv)

/-- Consecutive trace equations include one opposite pair. The sum
    of the two adjacent readings is consequently fixed by the gain.
    If the gain differs from the unit, that sum must vanish. -/
theorem particle_together_cancel (w : rw_marked Q e o f M D₀ P)
    (ne : ¬ SameRow Q q e)
    (ha : am_mul Q e o q a i) (hb : am_mul Q e o q b j)
    (bc : IntrinsicSum Q b c i) (da : IntrinsicSum Q d a j)
    (cd : IntrinsicSum Q c d o) : IntrinsicSum Q a b o := by
  have add := (an_group w).reversible.toProbeSum
  obtain ⟨m,ab⟩ := add.total a b
  obtain ⟨l,ij⟩ := add.total i j
  have qm := particle_merge w ab ha hb ij
  have ml := (an_group w).single (add.zero (ra_origin w) m).1
    (raq_medial w (an_swap w bc) da cd (an_swap w ab) ij)
  rcases ro_cases w m with mo|live
  · exact (ag_rows w am_refl am_refl mo).mp ab
  exact False.elim (ne (particle_action_cancel w live qm
    (am_move w am_one_left am_refl am_refl ml)))

#print axioms particle_together_odd
#print axioms particle_together_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
