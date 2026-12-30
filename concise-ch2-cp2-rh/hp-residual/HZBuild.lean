import HZRemove

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C E Y Z T L A₀ A₁ X₀ X₁ : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- Induct on the list. At each step, previously removed directions
    stay blank by orthogonality. No enumeration of the complement occurs. -/
theorem hz_build (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (choose : HYChoose I X) (seed : HOSpace Q e o F R N)
    (sum : IndexSum Q o S G) (sep : ∀ g h, S g → S h → SameRow Q g h → g = h)
    (present : ∀ h, S h → ∃ U V, HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (ru : HOSpace Q e o F R U) :
    ∃ B, HZCut Q e o F R N S U B ∧ (HMCore Q e o F R N U → HMCore Q e o F R N B) := by
  refine sum (fun S _ => (∀ g h, S g → S h → SameRow Q g h → g = h) →
    (∀ h, S h → ∃ Y Z, HMEigen Q e o F R (HMCore Q e o F R N) h Y Z) →
    ∃ B, HZCut Q e o F R N S U B ∧ (HMCore Q e o F R N U → HMCore Q e o F R N B))
    ?_ ?_ sep present
  · intro _ _
    exact ⟨U,⟨ru,ru,fun _ bad => bad.elim,fun _ _ _ _ _ => hm_pair_single w idx⟩,fun p => p⟩
  intro S G h ih fresh distinct all
  obtain ⟨B,prev,core⟩ := ih
    (fun _ _ sg sh => distinct _ _ (.inl sg) (.inl sh))
    (fun g sg => all g (.inl sg))
  obtain ⟨Y,Z,ev⟩ := all h (.inr rfl)
  obtain ⟨C,rc,keep,kill,rest⟩ := hz_remove w idx choose seed prev.2.1 ev
  refine ⟨C,⟨ru,rc,?_,?_⟩,fun input => keep (core input)⟩
  · rintro g (sg|rfl) V W other x cv
    · have diff : ¬ SameRow Q h g := fun hg =>
        fresh ((distinct h g (.inr rfl) (.inl sg) hg).symm ▸ sg)
      have rv := ho_valid other.1.1.1
      obtain ⟨_,bv⟩ := ht_pair_total w idx (ho_valid prev.2.1) rv
      have eq := rest V rv (fun _ yv => ht_orthogonal w idx
        (hk_full w idx (hm_full w idx ev)).1 (hk_full w idx (hm_full w idx other)).1 diff yv)
      exact am_trans (eq _ _ cv bv) (prev.2.2.1 g sg V W other _ bv)
    exact kill V W other x cv
  intro V rv quiet x y cv uv
  obtain ⟨_,bv⟩ := ht_pair_total w idx (ho_valid prev.2.1) (ho_valid rv)
  refine am_trans (rest V (ho_valid rv) ?_ _ _ cv bv)
    (prev.2.2.2 V rv (fun g sg => quiet g (.inl sg)) _ _ bv uv)
  intro t yv
  obtain ⟨_,vy⟩ := ht_pair_total w idx (ho_valid rv) (ho_valid ev.1.1.1)
  exact (aq_star_zero w (ht_pair_star w idx vy yv)).mpr (quiet h (.inr rfl) Y Z ev _ vy)

#print axioms hz_build
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
