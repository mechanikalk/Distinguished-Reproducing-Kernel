import HMAgree
import HMVisible

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}


variable {U V Y Z N O B₀ B₁ C₀ C₁ : (X × (α → X)) × (X × (α → X))}
variable {ν : α}

/-- The laws of one observation on an arbitrary total paired action. -/
def HMLaw (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop)
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X))) : Prop :=
  let D₀ := HMCore Q e o F R N
  D₀ N ∧
  (∀ Z, D₀ Z ↔ HOSpace Q e o F R Z ∧
    ∀ U V, HOSpace Q e o F R U → HOSpace Q e o F R V →
      (∀ Y, HMOrbit Q e o F R N Y → HMSame Q e o F U V Y) → HMSame Q e o F U V Z) ∧
  (∀ U V, D₀ U → HOAction Q e o F R U V → D₀ V) ∧
  (∀ U, D₀ U → ∃ V, HMAction Q e o F R D₀ U V) ∧
  (∀ U V Y, HMAction Q e o F R D₀ U V → HMAction Q e o F R D₀ U Y → HKSame Q e o I V Y) ∧
  (∀ U V, HMAction Q e o F R D₀ U V ↔ HMTest Q e o F R D₀ U V) ∧
  (∀ h U V, HMEigen Q e o F R D₀ h U V ↔ D₀ U ∧ HKEigen Q e o F R h U V) ∧
  (∀ h U V, HMEigen Q e o F R D₀ h U V → am_star Q e o h h ∧
    (∀ u, HTPair Q e o F U N u → ¬ SameRow Q u o) ∧
    ∀ Y Z a b, HOAction Q e o F R Y Z → HTPair Q e o F U Y a → HTPair Q e o F U Z b →
      am_mul Q e o h a b) ∧
  ∀ h U V Y Z, HMEigen Q e o F R D₀ h U V → HMEigen Q e o F R D₀ h Y Z →
    ∃ u v a b c, HTPair Q e o F U N u ∧ HTPair Q e o F Y N v ∧
      ¬ SameRow Q u o ∧ ¬ SameRow Q v o ∧ ¬ SameRow Q a o ∧ am_mul Q e o a u v ∧
      am_mul Q e o a U.1.1 b ∧ am_mul Q e o a U.2.1 c ∧
      HKSame Q e o I Y ((b,U.1.2),(c,U.2.2)) ∧
      ∀ t, am_mul Q e o t u v → SameRow Q t a

theorem hm_law (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V)
    (seed : HOSpace Q e o F R N) : HMLaw Q e o I F R N := by
  have inv := hm_invariant w idx total seed
  refine ⟨hm_seed_core seed,fun _ => hm_determined w idx seed,fun _ _ => hm_stable w idx total seed,
    ?_,fun _ _ _ one two => hk_unique w idx total one.2.2 two.2.2,
    fun _ _ => hm_self w idx inv,?_,?_,fun _ _ _ _ _ => hm_simple w idx seed⟩
  · intro U one
    obtain ⟨_,V,act,two⟩ := inv U one
    exact ⟨V,one,two,act⟩
  · intro h U V
    exact ⟨fun ev => ⟨ev.1.1,hm_full w idx ev⟩,fun pair =>
      hm_narrow inv pair.1 (hm_stable w idx total seed pair.1 pair.2.1) pair.2⟩
  intro h U V ev
  have full := hm_full w idx ev
  exact ⟨(hk_full w idx full).2.2,fun _ => hm_detect w idx ev,fun _ _ _ _ => hm_signal w idx full⟩

#print axioms HMLaw
#print axioms hm_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
