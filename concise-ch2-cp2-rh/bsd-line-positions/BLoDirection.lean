import BLoTail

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


/-- Each free step, also over a nonempty preceding family, supplies
    one fixed line before any depth, prime or endpoint is specified. -/
theorem blo_direction (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (pt : BULive Q e o A B x)
    (free : BUFree Q e o A B C x) :
    ∃ y z r a b, (C y ∨ SameRow Q x y) ∧ ¬ SameRow Q x z ∧
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧ BLoAt Q e o A B h r p a b x y z) ∧
    ∀ i G j m, BORepeat Q e o (BUCoeff Q e o A B h) i G → IntrinsicSum Q i e j →
      BGbEight Q e m →
      (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BLoTail Q e o A B h i j r m G a b x y z) := by
  obtain ⟨y,z,r,s,a,b,cy,ne,hr,ar,br,hs,room,ab,triple⟩ := blo_step w hA hB closed pt free
  have hh := ((bu_mask w hA hB).2 h mask).1
  refine ⟨y,z,r,a,b,cy,ne,bv_map (bv_join w (bv_keep hh nh)
    (bv_join w (bce_wide w hr) (bce_wide w hs))) ?_,?_⟩
  · rintro p hp ⟨keep,wide,ws⟩
    exact ⟨keep,blo_at w hr ar br hp wide mask hs room ws ab triple⟩
  intro i G j m path ij eight
  exact blo_tail w hA hB mask nh path ij eight hr ar br hs room ab triple

#print axioms blo_direction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
