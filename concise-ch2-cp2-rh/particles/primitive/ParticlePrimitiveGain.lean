import ParticlePrimitiveSwap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- At order one the observed gain is the same half that occurs on the
    critical shell. Transport this equality through the whole graph. -/
theorem particle_primitive_gain (w : rw_marked Q e o f M D₀ P) (two : IntrinsicSum Q e e r)
    (hh : IntrinsicSum Q H H e) (bb : IntrinsicSum Q b b v) (ve : IntrinsicSum Q v e r)
    (gain : ∀ F', OperatorGain Q e o 𝓣 b F' ↔ PowerSpace Q e o K e F') :
    ∀ F', OperatorGain Q e o 𝓣 H F' ↔ PowerSpace Q e o K e F' := by
  have eq := (an_group w).cancel (an_swap w ve) two am_refl
  have bh := ri_half_unique w bb hh eq
  intro F'
  refine Iff.trans ?_ (gain F')
  constructor
  · rintro ⟨G',fg,scalar⟩
    exact ⟨G',fg,fun x y z fy gz => am_move w (scalar x y z fy gz) (am_rev bh) am_refl am_refl⟩
  rintro ⟨G',fg,scalar⟩
  exact ⟨G',fg,fun x y z fy gz => am_move w (scalar x y z fy gz) bh am_refl am_refl⟩

/-- Both faces test the very same outputs, in any unit frame. -/
theorem particle_primitive_joint (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (gain : ∀ F', OperatorGain Q e o 𝓣 H F' ↔ PowerSpace Q e o K e F')
    (basis : PlaneFrame Q e o e i j) :
    (hs_isometry K (JointReading Q e o i j F' G') ↔ hs_isometry L (JointReading Q e o i j F' G')) ∧
    (hs_isometry K (JointReading Q e o i j F' G') ↔
      ∃ u v, PlaneFrame Q e o e u v ∧
      (∀ x a, F' x a ↔ ap_value Q e o x u a) ∧ (∀ x a, G' x a ↔ ap_value Q e o x v a)) ∧
    (hs_isometry K (JointReading Q e o i j F' G') →
      OperatorGain Q e o 𝓣 H F' ∧ OperatorGain Q e o 𝓣 H G' ∧
      ∃ u v, PlaneFrame Q e o e u v ∧
      F' u e ∧ F' v o ∧ G' u o ∧ G' v e ∧
      (∀ x, F' x o ↔ ∃ a, am_mul Q e o a v x) ∧
      (∀ x, G' x o ↔ ∃ a, am_mul Q e o a u x) ∧
      (¬ ∃ a, ∀ x b c, F' x b → G' x c → am_mul Q e o a b c) ∧
      ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' u v ∧ R' v u ∧
        ∀ x y, R' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)) := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  refine ⟨(hs_same_group sol _).1,particle_joint_labels w kc lp basis,?_⟩
  intro iso
  obtain ⟨u,v,source,first,second⟩ := (particle_joint_labels w kc lp basis).mp iso
  exact ⟨(gain _).mpr ((particle_primitive_label w kc two three).mpr ⟨u,first⟩),
    (gain _).mpr ((particle_primitive_label w kc two three).mpr ⟨v,second⟩),
    u,v,source,particle_primitive_swap w kc lp source first second⟩

#print axioms particle_primitive_gain
#print axioms particle_primitive_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
