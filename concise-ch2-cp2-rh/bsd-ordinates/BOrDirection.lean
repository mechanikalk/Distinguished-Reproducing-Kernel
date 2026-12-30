import BOrPair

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

/-- Fix the previous selection and a single next direction before
    specifying the cutoff or prime. Its two signs can be read on
    the very same column at every sufficiently late prime. -/
theorem bor_direction (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j) :
    BUIndependent Q e o A B j ↔
    ∃ C F x y z, BVPick Q e o A B i C F ∧ BUFree Q e o A B C x ∧
      BUPoint Q e o A B x y ∧ ¬ Whole Q e o y ∧ IntrinsicSum Q y z o ∧
      ∀ d, rc_count Q e o d → BVOutside Q e o (fun p =>
      ∃ b r a l m t u, Within Q e o d b ∧ Within Q e o d r ∧ IntrinsicSum Q b r p ∧
        IntrinsicSum Q l e t ∧ IntrinsicSum Q m e u ∧
        BVCell Q e o p x y t ∧ BVCell Q e o p x z u ∧ ¬ SameRow Q t u ∧
        BOrLoss Q e o A B h F G b p a l ∧ BOrLoss Q e o A B h F G r p a m) := by
  constructor
  · intro ind
    obtain ⟨n,two,prime,_⟩ := ((bu_mask w hA hB).2 h mask).2.1
    have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
    obtain ⟨C,x,chain,hit,rel⟩ := (bpo_relative w two prime hA hB mask nh).mp
      ((bu_advance w hi ij).mp ind)
    have free := (bpo_witness w two prime hA hB mask nh (bu_closed w chain).2 hit.1).mpr rel
    obtain ⟨F,pick⟩ := bv_pick chain
    obtain ⟨_,list,sub⟩ := bv_forget w pick
    have fresh : BVFresh Q F x := fun a b member xa =>
      free.1 ((bu_closed w chain).2.2.1 a x (sub a b member) (am_rev xa))
    obtain ⟨⟨y,pt⟩,u,c,a,nx,hc,cu,ha,oa⟩ := hit
    obtain ⟨b,cn,_⟩ := am_total w (ad_axis w cu) n
    have hb := whole_mul w hc (.inl prime.1) cn
    have eb : BPEven Q e o n b := ⟨c,hc,aq_comm w cn (cd_axis w prime.1)⟩
    obtain ⟨_,_,_,_,bb,bL,yy,CY,_,odd,_⟩ :=
      bpo_tangent_scale w prime hA hB pt hb eb (am_compose w cn nx cu) ha oa
    have ny : ¬ Whole Q e o y := fun hy => odd
      (bp_even_times w (bp_even_times w eb (whole_mul w hb hb bb) bL) (whole_mul w hy hy yy) CY)
    obtain ⟨z,neg,_⟩ := (an_group w).inverse y
    exact ⟨C,F,x,y,z,pick,free,pt,ny,neg,bor_pair w hA hB mask nh path list pt fresh ny neg⟩
  rintro ⟨C,F,x,y,_,pick,free,pt,_⟩
  exact ⟨_,bu_more (bv_forget w pick).1 ij ⟨y,pt⟩ free⟩

#print axioms bor_direction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
