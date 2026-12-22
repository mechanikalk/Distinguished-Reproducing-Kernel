import ParticleAreaCompare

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

/-- On the rotated section, the mean still reads the unit.
    Its two pure coefficients sum to the opposite of the old one. -/
theorem particle_area_neighbor (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (mn : IntrinsicSum Q m n g)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o)
    (unit : CyclicMean Q e o t x y z H' e)
    (pi : PowerSpace Q e o K r I') (move : SectionMove R' I' H') :
    (∀ a u v s p q b d, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
      AreaOutput Q e o f H' u s → AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q →
      IntrinsicSum Q p q b → IntrinsicSum Q b s d → am_mul Q e o t a d) ∧
    ((∃ u v p q, AreaOutput Q e o f H' e u ∧ AreaOutput Q e o f I' e v ∧
      AreaOutput Q e o f I' u p ∧ AreaOutput Q e o f H' v q ∧ IntrinsicSum Q p q o) ↔ ∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) ∧
    ((∃ i, am_mul Q e o c c i ∧ am_mul Q e o r i g) →
      (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
      ∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
      AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o) := by
  have mean := ((particle_cyclic_mean w kc lp two three neg ck dk back xy xz).2.1
    I' H' ph move e).mpr unit
  obtain ⟨i,j,k,ri,rj,rk,fitted⟩ := (particle_block_complete w kc two three pi.1).2.2.1 pi.2
  have ej := (mixed I' i j k pi ri rj rk fitted e).mp mean
  have other : PlaneFit Q e o I' (BlockTwo Q e o f) i e k o := by
    intro u A B C D block
    obtain ⟨_,hit,blend⟩ := fitted u A B C D block
    exact ⟨_,hit,particle_blend_move w blend ⟨am_refl,am_rev ej,am_refl,am_refl⟩⟩
  obtain ⟨ei,fk⟩ := particle_tripod_ends w kc pi other
  obtain ⟨_,_,_,eu,fv,uv,cp⟩ := particle_tripod_neighbor w kc first second fr gr aa bb neg mn ph rc fit ck move
  have ui := particle_section_single w kc two three pi.1 eu ei
  have vk := particle_section_single w kc two three pi.1 fv fk
  exact particle_area_compare w kc two three neg ph rc fit pi ri rk other
    ((ag_rows w ui vk am_refl).mp uv) cp

#print axioms particle_area_neighbor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
