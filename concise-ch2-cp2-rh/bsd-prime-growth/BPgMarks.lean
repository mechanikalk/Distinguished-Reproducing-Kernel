import BPgBalance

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

/-- For the very same two layers and a common excluded set, the
    multiplicity measured from the two grids equals the increment of
    the original totals' second differences. The lists may come from
    independent selections or merely from distinct live positions. -/
theorem bpg_marks (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (more : BORepeat Q e o G j H) (ij : IntrinsicSum Q i j k)
    (left : BVList Q e o A B i F) (right : BVList Q e o A B k I) :
    ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ ∀ p, BPgPrime Q e o t p →
      ∃ a b x y, BVTally Q e o A B p F a ∧ BVTally Q e o A B p I b ∧
        BGdJump Q e o (BOTotal Q e o G) p x ∧ BGdJump Q e o (BOTotal Q e o H) p y ∧
        IntrinsicSum Q b j a ∧ IntrinsicSum Q x j y := by
  have base := (bu_reading w hA hB mask).1
  have src := (bo_layer w base path).2
  have dst := (bo_layer w src more).2
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have l := (bv_fit w hA hB mask nh left path).mpr am_refl
  have r := (bv_fit w hA hB mask nh right (bsp_join w path more ij)).mpr am_refl
  obtain ⟨t,ht,nt,both⟩ := bv_join w l r
  refine ⟨t,ht,nt,?_⟩
  rintro p ⟨hp,pt⟩
  obtain ⟨⟨a,old,ax⟩,b,new,by'⟩ := both p hp pt
  obtain ⟨x,px⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨y,py⟩ := dst.1 p hp.1 hp.2.1
  have xj := bo_prime w src (bk_unit w one path) more hp px py
  refine ⟨a,b,x,y,old,new,(bgd_jump w src hp px).mpr am_refl,
    (bgd_jump w dst hp py).mpr am_refl,?_,xj⟩
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨s,ep⟩ := plus e p
  obtain ⟨d,bj⟩ := plus b j
  have dx := defect_assoc w bj (an_swap w xj) (by' y s py ep)
  have da := grp.cancel (an_swap w dx) (an_swap w (ax x s px ep)) am_refl
  exact (ag_rows w am_refl am_refl da).mp bj

#print axioms bpg_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
