import BObBound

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

/-- Cancelling the positive multiplier 2d leaves only the two
    remainders measured in the adjacent scans. -/
theorem bob_half (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (hg : rc_count Q e o g)
    (dg : am_mul Q e o d g b)
    (two : IntrinsicSum Q e e p) (pd : am_mul Q e o p d q)
    (hu : Whole Q e o u) (hv : Whole Q e o v)
    (qu : am_mul Q e o q u x) (qv : am_mul Q e o q v y)
    (la : IntrinsicSum Q l a x) (lc : IntrinsicSum Q l c y)
    (ha : Box Q e o a b) (hc : Box Q e o c b) :
    BCnGap Q e o u v g := by
  have grp := an_group w
  obtain ⟨z,vz⟩ := grp.reversible.onto v u
  have hz := bpo_diff w hu hv (an_swap w vz)
  obtain ⟨j,dz,_⟩ := am_total w (cd_axis w hd) z
  obtain ⟨k,qz,_⟩ := am_total w (ad_axis w qv) z
  have kc := az_difference w (ag_distrib w vz qv qz qu) la lc
  refine ⟨z,vz,be_drop w hd nd hg hz dz dg ?_⟩
  exact bb_middle_half w two hd pd hz (count_mul w hd hg dg) dz qz
    (fun _ bb => bq_box_diff w ha hc kc bb)

#print axioms bob_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
