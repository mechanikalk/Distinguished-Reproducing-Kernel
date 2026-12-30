import HASignal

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
variable {N U V W B C D₁ E Y Z T L A₀ A₁ X₀ X₁ : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {D₀ E₀ : X → X → Prop}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- Read a single observer at the original unit and at its projected
    component. The observer is chosen before both tests. -/
def HARead (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X))) (h : X) (W : (X × (α → X)) × (X × (α → X))) (x y : X) : Prop :=
  ∃ B, HASignal Q e o F R N h B ∧ HTPair Q e o F B N x ∧ HTPair Q e o F B W y

theorem ha_keep (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F) (seed : HOSpace Q e o F R N)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (part : HWPart Q e o F N U W) (read : HASignal Q e o F R N h B)
    (bn : HTPair Q e o F B N x) (bw : HTPair Q e o F B W y) : SameRow Q x y := by
  obtain ⟨_,scale⟩ := part.2.1
  have core := hy_keep w idx ev.1.1 part.1 scale
  obtain ⟨_,test⟩ := ha_force w idx seed ev read
  have ru := ho_valid ev.1.1.1
  obtain ⟨_,un⟩ := ht_pair_total w idx ru (ho_valid seed)
  obtain ⟨_,nu⟩ := ht_pair_total w idx (ho_valid seed) ru
  obtain ⟨_,uw⟩ := ht_pair_total w idx ru part.1
  obtain ⟨_,wu⟩ := ht_pair_total w idx part.1 ru
  have same := am_star_congr w (ht_pair_star w idx nu un) (ht_pair_star w idx wu uw)
    (am_rev (part.2.2 _ _ wu nu))
  exact am_congr w (test _ (hm_seed_core seed) _ _ un bn) (test _ core _ _ uw bw) am_refl same

theorem ha_read (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F) (seed : HOSpace Q e o F R N)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (part : HWPart Q e o F N U W) :
    HARead Q e o F R N h W x y ↔ Aligned Q e x ∧ SameRow Q x y := by
  constructor
  · rintro ⟨B,read,bn,bw⟩
    exact ⟨ht_pair_axis w idx bn,ha_keep w idx seed ev part read bn bw⟩
  rintro ⟨rx,xy⟩
  obtain ⟨B,core,read,bn⟩ := ha_find w idx seed ev rx
  obtain ⟨_,bw⟩ := ht_pair_total w idx (ho_valid core.1) part.1
  exact ⟨B,read,bn,hw_rows w bw (am_trans (am_rev (ha_keep w idx seed ev part read bn bw)) xy)⟩

/-- No change of observer outside the original family can use the
    remaining orbit to alter the reading at a removed value. -/
theorem ha_silent (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F) (seed : HOSpace Q e o F R N)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (read : HASignal Q e o F R N h B)
    (proj : HZProject Q e o I F R N S) (sh : S h) (cut : HZCut Q e o F R N S N T)
    (core : HMCore Q e o F R T Y) (by' : HTPair Q e o F B Y x) : SameRow Q x o := by
  obtain ⟨old,off⟩ := ((proj.2.2 T cut).2.1 Y).mp core
  obtain ⟨_,test⟩ := ha_force w idx seed ev read
  have ru := ho_valid ev.1.1.1
  have ry := ho_valid core.1
  obtain ⟨_,uy⟩ := ht_pair_total w idx ru ry
  obtain ⟨_,yu⟩ := ht_pair_total w idx ry ru
  have zero := (aq_star_zero w (ht_pair_star w idx yu uy)).mpr (off h sh U V ev _ yu)
  exact (am_zero w (test Y old _ _ uy by')).mpr (.inr zero)

#print axioms HARead
#print axioms ha_keep
#print axioms ha_read
#print axioms ha_silent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
