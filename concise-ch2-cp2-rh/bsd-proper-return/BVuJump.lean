import BVuSlope
import BSzGrid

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

/-- The second difference of the actual double total at p times 2^i.
    The three summands are the prime label, i squared, and j times i+1.
    Both the endpoint and the full row are fixed before the reading. -/
def BVuJump (Q : X → X → Prop) (e o i j r : X)
    (F H : X → X → Prop) (p : X) : Prop :=
  ∀ a m d l z x y, F p a → am_mul Q e o p r m → am_mul Q e o i i d →
    IntrinsicSum Q i e l → am_mul Q e o j l z → IntrinsicSum Q a d x →
      (BInJump Q e o H m y ↔ IntrinsicSum Q x z y)

theorem bvu_jump (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e q) (prime : CountPrime Q e o q)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BInStack Q e o (BUCoeff Q e o A B h) i G)
    (pow : rpow_at Q e o q i r) (walk : BORepeat Q e o G j H)
    (hp : CountPrime Q e o p) (diff : ¬ SameRow Q q p) :
    BVuJump Q e o i j r (BUCoeff Q e o A B h) H p := by
  intro a m d l z x y pa pr ii il jl ax
  have src := (bu_reading w hA hB mask).1
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have fac := bsp_factor_base w (bu_law w hA hB ((bu_mask w hA hB).2 h mask).1)
  obtain ⟨_,ee,_,div⟩ := ((bu_mask w hA hB).2 h mask).2.1
  have omitted := cd_move w div ((an_group w).single ee two) am_refl
  have blank : BUCoeff Q e o A B h q o := bu_at w prime (.inl ⟨omitted,am_refl⟩) (am_null w)
  have data := (bin_layer w src path).2
  have out := (bo_layer w data walk).2
  obtain ⟨hr,nr⟩ := tally_input w ((multiplicity_power w prime pow q).1 am_refl)
  have hm := count_mul w hp.1 hr pr
  have nm := aq_live w pr hp.2.1 nr
  have ne := fun eq => hp.2.2.1 (factor_one w hp.1 hr (am_move w pr am_refl am_refl eq)).1
  obtain ⟨b,mb⟩ := data.1 m hm nm
  obtain ⟨c,mc⟩ := out.1 m hm nm
  have ab := bsz_square w src one fac prime blank hp diff pa path pow pr ii mb
  have last := bvu_insert w src one fac prime hp diff path pow pr il
  have xz := (ag_rows w ((an_group w).single ab ax) am_refl am_refl).mp
    (bvu_slope w data hm nm mb last walk mc jl)
  exact (bin_jump_iff w out hm nm ne mc).trans
    ⟨fun cy => (ag_rows w am_refl am_refl cy).mp xz,fun xy => (an_group w).single xz xy⟩

#print axioms BVuJump
#print axioms bvu_jump
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
