import HZOrbit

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

/-- The restriction neither acquires spurious eigenpairs nor loses
    an old one whose value is apart from all selected rows. -/
theorem hz_eigen (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V) (seed : HOSpace Q e o F R N)
    (rt : HOSpace Q e o F R T)
    (cycle : ∀ Y, HMCore Q e o F R T Y ↔ HMCore Q e o F R N Y ∧ HZQuiet Q e o F R N S Y) :
    HMEigen Q e o F R (HMCore Q e o F R T) h U V ↔
      HMEigen Q e o F R (HMCore Q e o F R N) h U V ∧
        ∀ g, S g → ¬ SameRow Q g h := by
  constructor
  · intro ev
    obtain ⟨cu,off⟩ := (cycle U).mp ev.1.1
    have cv := ((cycle V).mp ev.1.2.1).1
    have old := hm_narrow (hm_invariant w idx total seed) cu cv (hm_full w idx ev)
    refine ⟨old,?_⟩
    intro g sg gh
    have same : HMEigen Q e o F R (HMCore Q e o F R N) g U V :=
      ⟨old.1,old.2.1,fun _ dw _ _ uy vy =>
        am_move w (old.2.2 _ dw _ _ uy vy) (am_rev gh) am_refl am_refl⟩
    obtain ⟨a,uu,live⟩ := ev.2.1
    exact live (off g sg U V same a uu)
  rintro ⟨old,diff⟩
  have off : HZQuiet Q e o F R N S U := by
    intro g sg Y Z other _ uy
    exact ht_orthogonal w idx (hk_full w idx (hm_full w idx old)).1
      (hk_full w idx (hm_full w idx other)).1 (fun hg => diff g sg (am_rev hg)) uy
  exact hm_narrow (hm_invariant w idx total rt)
    ((cycle U).mpr ⟨old.1.1,off⟩)
    ((cycle V).mpr ⟨old.1.2.1,hz_stable w idx off old.1.2.2⟩) (hm_full w idx old)

/-- Collect the conclusions about this particular generator. -/
def HZCycle (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop)
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X))) (S : X → Prop) (T : (X × (α → X)) × (X × (α → X))) : Prop :=
  HZCut Q e o F R N S N T ∧
    (∀ Y, HMCore Q e o F R T Y ↔ HMCore Q e o F R N Y ∧ HZQuiet Q e o F R N S Y) ∧
    (∀ U, HMCore Q e o F R T U → ∃ V, HMAction Q e o F R (HMCore Q e o F R T) U V ∧
      ∀ Y, HMAction Q e o F R (HMCore Q e o F R T) U Y → HKSame Q e o I V Y) ∧
    (∀ U V, HMAction Q e o F R (HMCore Q e o F R T) U V ↔
      HMTest Q e o F R (HMCore Q e o F R T) U V) ∧
    ∀ h U V, HMEigen Q e o F R (HMCore Q e o F R T) h U V ↔
      HMEigen Q e o F R (HMCore Q e o F R N) h U V ∧ ∀ g, S g → ¬ SameRow Q g h

theorem hz_cycle (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V)
    (existsCut : ∀ U, HOSpace Q e o F R U → ∃ B, HZCut Q e o F R N S U B)
    (base : HMCore Q e o F R N T) (cut : HZCut Q e o F R N S N T) :
    HZCycle Q e o I F R N S T := by
  have cycle : ∀ Y, HMCore Q e o F R T Y ↔ HMCore Q e o F R N Y ∧ HZQuiet Q e o F R N S Y :=
    fun _ => ⟨hz_inside w idx total cut.1 base cut.2.2.1,
      fun pair => hz_generate w idx total cut existsCut pair.1 pair.2⟩
  have inv := hm_invariant w idx total cut.2.1
  refine ⟨cut,cycle,?_,fun _ _ => hm_self w idx inv,
    fun _ _ _ => hz_eigen w idx total cut.1 cut.2.1 cycle⟩
  intro U core
  obtain ⟨_,V,uv,cv⟩ := inv U core
  exact ⟨V,⟨core,cv,uv⟩,fun _ uy => hk_unique w idx total uv uy.2.2⟩

#print axioms hz_eigen
#print axioms HZCycle
#print axioms hz_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
