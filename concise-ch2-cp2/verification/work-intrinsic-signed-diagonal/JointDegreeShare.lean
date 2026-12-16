import JointDegreeSelect

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)

/-- At the first unit cell, the projective quadrance and spread
    coincide. This uses only the incidence geometry. -/
theorem joint_degree_half (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (two : Plus Q e f e e h) (metric : Projective.metric Q e true o e u v) :
    u=v ∧ Times Q e f h u e := by
  have form := p.unit_form two
  have inv := (base_spread p anc form).mp
    (show Projective.spread Q e true o e v from ⟨u,metric⟩)
  obtain ⟨_,pair,inc⟩ := form
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin
    ((p.incidence.projective_plus p.moves _ _ _).mp inc) two
  obtain ⟨_,_,prod⟩ := compact_ratio p anc (unit_central ab) pair metric
  obtain rfl := p.incidence.rays.single prod (p.unit_left (product_axes prod).2)
  exact ⟨rfl,inv⟩

/-- With d = b + a and d·w = 1, the weighted shell share a·w is
    bounded by the measured quadrance precisely when a ≤ b. -/
theorem joint_degree_share (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (total : Plus Q e f b a d) (dw : Times Q e f d w e)
    (sw : SquareValue Q e f w) (aw : Times Q e f a w t)
    (metric : Projective.metric Q e true o e u v) :
    NormBelow Q e f t u ↔ NormBelow Q e f a b := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨h,two⟩ := op.sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  have inv := (joint_degree_half p anc ab two metric).2
  have cent : NormsCentral Q e f := unit_central ab
  have sh := square_sum p anc (unit_square p) (unit_square p) two
  have nh := norm_sum_live p (unit_square p) (unit_square p) p.unit two
  have nw := live_right p dw p.unit
  have rb := ((p.incidence.projective_plus p.moves _ _ _).mpr total).1
  obtain ⟨_,bw⟩ := p.product rb (product_axes dw).2
  have add := op.commute p.origin (p.right_dist total bw aw dw)
  obtain ⟨_,ht⟩ := p.product two.1 (product_axis aw)
  have one := p.unit_right (product_axis aw)
  have dbl := p.left_dist two one one (ab ht)
  exact (norm_mul_iff p cent sh nh ht inv).symm.trans
    ((norm_add_iff p dbl add).trans (norm_mul_iff p cent sw nw (ab aw) (ab bw)))

/-- An admissible shell already supplies the positive response at the
    ceiling. The displayed inverse is tied to this very label, even
    when K admits several readings of the unit diagonal. -/
theorem joint_degree_weight (g : DiagonalClosed (Links K) K e f o)
    (s : Shell K e f e d a) (sa : SquareValue (Links K) e f a) :
    ∃ w, Temperature.Response K e f e 1 1 w ∧ Times (Links K) e f d w e := by
  have p := g.1.spine
  obtain ⟨h,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial (Links K) e e from .inl rfl) (.inl rfl)
  obtain ⟨_,sq⟩ := p.product two.1 two.1
  have ca := joint_degree_complement p two sq s
  have anc := g.1.contact
  have sh := square_sum p anc (unit_square p) (unit_square p) two
  have nh := norm_sum_live p (unit_square p) (unit_square p) p.unit two
  have four := p.left_dist two (p.unit_right two.1) (p.unit_right two.1) sq
  have sc := square_sum p anc sh sh four
  have nc := norm_sum_live p sh sh nh four
  have sd := square_sum p anc sc sa ca
  have nd := norm_sum_live p sc sa nc ca
  obtain ⟨w,rw,_,dw,_⟩ := p.two_sided_inverse ca.1 nd
  have sw := square_inverse p (unit_central g.order) sd dw
  exact ⟨w,⟨sw,d,d,w,s.1,⟨e,⟨ca.1,rfl⟩,p.unit_left ca.1⟩,
    ⟨e,⟨rw,rfl⟩,p.unit_left rw⟩,dw⟩,dw⟩

#print axioms joint_degree_half
#print axioms joint_degree_share
#print axioms joint_degree_weight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
