import BEnCompare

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

/-- The strict comparison is inhabited on the recovered cubic with
    constant term two cubed, already at the first nonempty depth. -/
theorem ben_eight (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ q c h C F R, IntrinsicSum Q e e q ∧ CountPrime Q e o q ∧ hs_cube Q e o q c ∧
      BUMask Q e o o c h ∧ ¬ SameRow Q h o ∧ BCuCorners Q e o o c e C F R ∧
      BEnCompare Q e o o c q e C R ∧
      BVOutside Q e o (fun p => ∀ G, BORepeat Q e o (BUCoeff Q e o o c h) e G →
        BEnMatch Q e o o c q R (BOTotal Q e o G) p) := by
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨q,_,c,x,y,h,two,prime,_,cube,_,pt,free,mask,nh,_⟩ :=
    (bsg_result w kc lc).2.1 i hi
  have zero : Whole Q e o o := .inl (rc_null am_refl)
  have hc := bp_whole_cube w (.inl prime.1) cube
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have chain := bu_more (bu_begin am_refl) step (show BULive Q e o o c x from ⟨y,pt⟩) free
  obtain ⟨F,pick⟩ := bv_pick chain
  obtain ⟨R,_,_,corners,_⟩ := bcu_count w zero hc mask nh two pick
  exact ⟨q,c,h,_,F,R,two,prime,cube,mask,nh,corners,
    ben_compare w zero hc mask nh two prime corners (am_one_live w),
    bv_map (ben_nodes w zero hc mask nh two prime corners)
      (fun _ _ good _ path => (good.2 e _ path).1.mpr am_refl)⟩

#print axioms ben_eight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
