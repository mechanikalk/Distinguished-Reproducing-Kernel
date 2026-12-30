import BSrRate

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

/-- The last position shares a prime with the period. Thus the actual
    scan gives a strictly smaller, positive count for every period > 1. -/
theorem bsr_period (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k)
    (nk : ¬ SameRow Q k o) (kt : IntrinsicSum Q k e t) :
    ∃ m, BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m ∧
      rc_count Q e o m ∧ ¬ SameRow Q m o ∧ Smaller Q e o m t := by
  have ht := rc_succ hk kt
  have nt := roc_live w hk kt
  have te : ¬ SameRow Q t e := fun eq => nk (am_rev ((an_group w).cancel
    ((rc_add_zero w am_refl).mpr am_refl) (an_swap w kt) (am_rev eq)))
  obtain ⟨p,hp,pt⟩ := count_prime_factor w ht nt te
  have hit : BSpRough Q e o t (BAOnes Q e) t o :=
    .inl ⟨fun avoid => avoid p hp pt pt,am_refl⟩
  obtain ⟨m,old⟩ := bo_exists w (bsp_rough_data w (ba_ones w) ht nt) (rc_null am_refl) hk
  have scan := bo_next hk old kt (.inl ⟨cd_zero w ht am_refl,o,hit,(rc_add_zero w am_refl).mpr am_refl⟩)
  obtain ⟨hm,nm⟩ := bge_scan w ht nt scan
  exact ⟨m,scan,hm,nm,bl_before w (bmo_hits w old).2 kt⟩

#print axioms bsr_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
