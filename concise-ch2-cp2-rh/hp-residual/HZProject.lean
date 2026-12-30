import HZBuild
import HZModes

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

/-- Membership in the determined family is a property of the
    measured rows within the observed space. -/
theorem hz_rows (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (core : HMCore Q e o F R N B) (rc : HOSpace Q e o F R C)
    (same : HKSame Q e o I B C) : HMCore Q e o F R N C := by
  have rb := ho_valid core.1
  have change : ∀ U, HOSpace Q e o F R U → ∀ x y, HTPair Q e o F U B x → HTPair Q e o F U C y → SameRow Q x y := by
    intro U ru
    intro x y ub uc
    obtain ⟨_,bu⟩ := ht_pair_total w idx rb (ho_valid ru)
    obtain ⟨_,cu⟩ := ht_pair_total w idx (ho_valid rc) (ho_valid ru)
    exact am_star_congr w (ht_pair_star w idx bu ub) (ht_pair_star w idx cu uc)
      (hk_pair_change w idx same bu cu)
  refine ⟨rc,?_⟩
  intro a U V ru rv tests x y uc vc
  obtain ⟨_,ub⟩ := ht_pair_total w idx (ho_valid ru) rb
  obtain ⟨_,vb⟩ := ht_pair_total w idx (ho_valid rv) rb
  exact am_move w (core.2 a U V ru rv tests _ _ ub vb) am_refl
    (change U ru _ _ ub uc) (change V rv _ _ vb vc)

def HZProject (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop)
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X))) (S : X → Prop) : Prop :=
  (∀ U, HOSpace Q e o F R U → ∃ B, HZCut Q e o F R N S U B) ∧
  (∀ U B, HZCut Q e o F R N S U B →
    (∀ C, HZCut Q e o F R N S U C → HKSame Q e o I B C) ∧
    (HMCore Q e o F R N U → HMCore Q e o F R N B) ∧
    HZCut Q e o F R N S B B ∧
    (∀ V C, HZCut Q e o F R N S V C → ∀ x y,
      HTPair Q e o F B V x → HTPair Q e o F U C y → SameRow Q x y) ∧
    ∀ V C, HOAction Q e o F R U V → HOAction Q e o F R B C → HZCut Q e o F R N S V C) ∧
  ∀ T, HZCut Q e o F R N S N T → HZCycle Q e o I F R N S T

/-- The projection is forced on every observer. The combined law
    makes no reference to a prime, trace, or individual mass. -/
theorem hz_project (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (choose : HYChoose I X) (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V) (seed : HOSpace Q e o F R N)
    (sum : IndexSum Q o S G) (sep : ∀ g h, S g → S h → SameRow Q g h → g = h)
    (present : ∀ h, S h → ∃ U V, HMEigen Q e o F R (HMCore Q e o F R N) h U V) :
    HZProject Q e o I F R N S := by
  have build := fun {U} (ru : HOSpace Q e o F R U) =>
    hz_build w idx choose seed sum sep present ru
  have all : ∀ U, HOSpace Q e o F R U → ∃ B, HZCut Q e o F R N S U B := by
    intro U ru
    obtain ⟨B,cut,_⟩ := build ru
    exact ⟨B,cut⟩
  have keep : ∀ U B, HZCut Q e o F R N S U B →
      HMCore Q e o F R N U → HMCore Q e o F R N B := by
    intro U B cut core
    obtain ⟨C,other,kept⟩ := build cut.1
    exact hz_rows w idx (kept core) cut.2.1 (hz_unique w idx other cut)
  refine ⟨all,?_,fun T cut =>
    hz_cycle w idx total all (keep N T cut (hm_seed_core seed)) cut⟩
  intro U B cut
  exact ⟨fun _ => hz_unique w idx cut,keep U B cut,
    ⟨cut.2.1,cut.2.1,cut.2.2.1,fun _ _ _ _ _ => hm_pair_single w idx⟩,
    fun _ _ other _ _ => hz_adjoint w idx cut other,fun _ _ => hz_next w idx total cut⟩

#print axioms hz_rows
#print axioms HZProject
#print axioms hz_project
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
