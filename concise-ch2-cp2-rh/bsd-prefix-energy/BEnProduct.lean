import BRcReturn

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

/-- When p changes by t to q, the second scan changes by q.
    Multiplying the two scans retains a square and the signed
    product of the old second scan with t. -/
theorem ben_product (w : rw_marked Q e o f M D P)
    (old : Box Q e o a c)
    (pq : IntrinsicSum Q p t q) (inc : Box Q e o t x)
    (qq : am_mul Q e o q q r) (sr : am_mul Q e o s r l)
    (sq : am_mul Q e o s q b) (ab : IntrinsicSum Q a b d)
    (ap : am_mul Q e o a p u) (dq : am_mul Q e o d q v)
    (cx : am_mul Q e o c x y) :
    ∃ g h, Box Q e o g y ∧ IntrinsicSum Q u l h ∧ IntrinsicSum Q h g v := by
  have plus := (an_group w).reversible.toProbeSum.total
  have axis := bx_box_axis w old
  obtain ⟨g,at',_⟩ := am_total w axis t
  obtain ⟨i,aq,_⟩ := am_total w axis q
  obtain ⟨h,ul⟩ := plus u l
  have ug := ag_distrib w pq ap at' aq
  have il := ad_right w (an_group w) ab aq (am_compose w sq qq sr) dq
  obtain ⟨j,gl⟩ := plus g l
  exact ⟨g,h,bq_box_mul w old inc at' cx,ul,
    defect_assoc w ul (an_swap w gl) (az_rotate w ug gl il)⟩

/-- The old signed product can be on either side of zero.
    Only its increment involving the new entry is bounded. -/
theorem ben_shift (w : rw_marked Q e o f M D P)
    (prev : Within Q e o a b)
    (cu : IntrinsicSum Q c u b) (al : IntrinsicSum Q a l m)
    (cy : IntrinsicSum Q c y d) (dv : IntrinsicSum Q d v n)
    (box : Box Q e o g y) (ul : IntrinsicSum Q u l h) (hg : IntrinsicSum Q h g v) :
    Within Q e o m n := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,bl⟩ := plus b l
  obtain ⟨j,iy⟩ := plus i y
  have mi := bds_harmonic_add w prev (bo_inside w) al bl
  have ch := az_rotate w cu ul bl
  obtain ⟨k,hy⟩ := plus h y
  have dh := defect_assoc w cy (an_swap w hy) (az_rotate w ch hy iy)
  exact within_trans w mi (bhw_absorb w box iy
    (an_swap w (defect_assoc w dh hg dv)))

#print axioms ben_product
#print axioms ben_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
