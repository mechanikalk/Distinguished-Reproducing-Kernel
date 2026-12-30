import BCnBase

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

theorem bcn_gap_add (w : rw_marked Q e o f M D P)
    (gap : BCnGap Q e o x y a) (other : BCnGap Q e o u v b)
    (xu : IntrinsicSum Q x u r) (yv : IntrinsicSum Q y v s) (ab : IntrinsicSum Q a b t) :
    BCnGap Q e o r s t := by
  obtain ⟨i,yi,left⟩ := gap
  obtain ⟨j,vj,right⟩ := other
  obtain ⟨k,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  exact ⟨k,bp_grid w yi vj xu yv ij,be_plus w left right ij ab⟩

theorem bcn_gap_extent (w : rw_marked Q e o f M D P)
    (ab : Within Q e o a b) (gap : BCnGap Q e o x y a) : BCnGap Q e o x y b := by
  obtain ⟨i,yi,small⟩ := gap
  exact ⟨i,yi,be_extent w ab small⟩

theorem bcn_gap_scale (w : rw_marked Q e o f M D P) (gap : BCnGap Q e o x y a)
    (cost : Box Q e o k b) (kx : am_mul Q e o k x u) (ky : am_mul Q e o k y v)
    (ba : am_mul Q e o b a t) : BCnGap Q e o u v t := by
  obtain ⟨i,yi,small⟩ := gap
  obtain ⟨j,ki,_⟩ := am_total w (ad_axis w kx) i
  exact ⟨j,ag_distrib w yi ky ki kx,bq_box_mul w cost small ki ba⟩

theorem bcn_gap_join (w : rw_marked Q e o f M D P)
    (left : BCnGap Q e o x y a) (right : BCnGap Q e o y z b) (ab : IntrinsicSum Q a b c) :
    BCnGap Q e o x z c := by
  obtain ⟨i,yi,small⟩ := left
  obtain ⟨j,zj,other⟩ := right
  obtain ⟨k,ji⟩ := (an_group w).reversible.toProbeSum.total j i
  exact ⟨k,az_rotate w zj ji yi,be_plus w other small ji (an_swap w ab)⟩

theorem bcn_gap_pair (w : rw_marked Q e o f M D P)
    (left : Box Q e o x a) (right : Box Q e o y b) (ab : IntrinsicSum Q a b c) :
    BCnGap Q e o x y c := by
  obtain ⟨i,yi⟩ := (an_group w).reversible.onto y x
  exact ⟨i,yi,bq_box_diff w left right (an_swap w yi) ab⟩

#print axioms bcn_gap_add
#print axioms bcn_gap_extent
#print axioms bcn_gap_scale
#print axioms bcn_gap_join
#print axioms bcn_gap_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
