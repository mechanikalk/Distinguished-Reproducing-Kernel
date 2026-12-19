import HYReturn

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

/-- Test against all representatives at the selected values. -/
def HZQuiet (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X))) (S : X → Prop) (U : (X × (α → X)) × (X × (α → X))) : Prop :=
  ∀ h, S h → ∀ Y Z, HMEigen Q e o F R (HMCore Q e o F R N) h Y Z →
    ∀ x, HTPair Q e o F U Y x → SameRow Q x o

/-- Remove the selected readings, leaving every other perpendicular
    test unchanged. Neither a projection formula nor an action is supplied. -/
def HZCut (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X))) (S : X → Prop) (U B : (X × (α → X)) × (X × (α → X))) : Prop :=
  HOSpace Q e o F R U ∧ HOSpace Q e o F R B ∧ HZQuiet Q e o F R N S B ∧
    ∀ Y, HOSpace Q e o F R Y → HZQuiet Q e o F R N S Y → HMSame Q e o F B U Y

theorem hz_unique (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (one : HZCut Q e o F R N S U B) (two : HZCut Q e o F R N S U C) :
    HKSame Q e o I B C := by
  have rb := ho_valid one.2.1
  have rc := ho_valid two.2.1
  obtain ⟨_,bb⟩ := ht_pair_total w idx rb rb
  obtain ⟨_,cc⟩ := ht_pair_total w idx rc rc
  obtain ⟨_,bc⟩ := ht_pair_total w idx rb rc
  obtain ⟨_,cb⟩ := ht_pair_total w idx rc rb
  obtain ⟨_,ub⟩ := ht_pair_total w idx (ho_valid one.1) rb
  obtain ⟨_,uc⟩ := ht_pair_total w idx (ho_valid one.1) rc
  exact hm_two_tests w idx bb cc bc cb
    (am_trans (one.2.2.2 B one.2.1 one.2.2.1 _ _ bb ub)
      (am_rev (two.2.2.2 B one.2.1 one.2.2.1 _ _ cb ub)))
    (am_trans (two.2.2.2 C two.2.1 two.2.2.1 _ _ cc uc)
      (am_rev (one.2.2.2 C two.2.1 two.2.2.1 _ _ bc uc)))

theorem hz_adjoint (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (one : HZCut Q e o F R N S U B) (two : HZCut Q e o F R N S V C)
    (bv : HTPair Q e o F B V x) (uc : HTPair Q e o F U C y) : SameRow Q x y := by
  have rb := ho_valid one.2.1
  have rc := ho_valid two.2.1
  obtain ⟨_,vb⟩ := ht_pair_total w idx (ho_valid two.1) rb
  obtain ⟨_,cb⟩ := ht_pair_total w idx rc rb
  obtain ⟨_,bc⟩ := ht_pair_total w idx rb rc
  exact am_trans (am_star_congr w (ht_pair_star w idx vb bv) (ht_pair_star w idx cb bc)
    (am_rev (two.2.2.2 B one.2.1 one.2.2.1 _ _ cb vb))) (one.2.2.2 C two.2.1 two.2.2.1 _ _ bc uc)

theorem hz_stable (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (quiet : HZQuiet Q e o F R N S U) (uv : HOAction Q e o F R U V) :
    HZQuiet Q e o F R N S V := by
  intro h sh Y Z ev _ vy
  obtain ⟨_,uy⟩ := ht_pair_total w idx (ho_valid uv.1) (ho_valid ev.1.1.1)
  exact (am_zero w (hy_signal w idx ev uv uy vy)).mpr (.inr (quiet h sh Y Z ev _ uy))

theorem hz_next (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V) (one : HZCut Q e o F R N S U B)
    (uv : HOAction Q e o F R U V) (bc : HOAction Q e o F R B C) :
    HZCut Q e o F R N S V C := by
  refine ⟨uv.2.1,bc.2.1,hz_stable w idx one.2.2.1 bc,?_⟩
  intro Y ry quiet x y cy vy
  obtain ⟨Z,yz⟩ := total Y ry
  obtain ⟨_,bz⟩ := ht_pair_total w idx (ho_valid bc.1) (ho_valid yz.2.1)
  obtain ⟨_,uz⟩ := ht_pair_total w idx (ho_valid uv.1) (ho_valid yz.2.1)
  exact am_trans ((hk_symmetry w idx bc).2.2 _ _ yz _ _ cy bz)
    (am_trans (one.2.2.2 Z yz.2.1 (hz_stable w idx quiet yz) _ _ bz uz)
      (am_rev ((hk_symmetry w idx uv).2.2 _ _ yz _ _ vy uz)))

#print axioms HZQuiet
#print axioms HZCut
#print axioms hz_unique
#print axioms hz_adjoint
#print axioms hz_stable
#print axioms hz_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
