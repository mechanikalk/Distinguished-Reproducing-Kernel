import ReturnFibreMean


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
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {s : X}

/-- For a fixed product b c = h², the gap between (b+c)² and
    (h+h)² is the square of the difference between b and c. -/
theorem fr_gap (p : Spine Q e f o) (ab : Abelian Q e f)
    (bc : Times Q e f b c a) (hh : Times Q e f h h a)
    (sum : Plus Q e f b c d) (dbl : Plus Q e f h h j)
    (ct : Plus Q e f c t b) (jj : Times Q e f j j x)
    (tt : Times Q e f t t y) (dd : Times Q e f d d z) :
    Plus Q e f x y z := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨u,bb⟩ := op.sum_exists p.origin (product_axes bc).1 (product_axes bc).1
  obtain ⟨v,cc⟩ := op.sum_exists p.origin (product_axes bc).2 (product_axes bc).2
  have du := op.commute p.origin
    (add_chain p (op.commute p.origin ct) (op.commute p.origin sum) bb)
  have vd := op.commute p.origin (add_chain p (op.commute p.origin ct) cc sum)
  obtain ⟨_,bv⟩ := p.product (product_axes bc).1 cc.1
  obtain ⟨_,hj⟩ := p.product (product_axes hh).1 dbl.1
  obtain rfl := op.single p.origin (p.left_dist cc bc bc bv) (p.left_dist dbl hh hh hj)
  obtain ⟨_,uv⟩ := p.product bb.1 cc.1
  obtain rfl := op.single p.origin (p.right_dist bb bv bv uv) (p.right_dist dbl hj hj jj)
  exact fr_difference p ab uv du vd dd tt

/-- The equal factors give a least sum. Square-order reflection includes
    the case where the product or the sum vanishes. -/
theorem fr_least (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sb : SquareValue Q e f b) (sc : SquareValue Q e f c) (sh : SquareValue Q e f h)
    (bc : Times Q e f b c a) (hh : Times Q e f h h a)
    (sum : Plus Q e f b c d) (dbl : Plus Q e f h h j) :
    NormBelow Q e f j d := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨t,ct⟩ := op.solve p.origin (product_axes bc).2 (product_axes bc).1
  have ft := norm_fixed_gap p (norm_square_fixed p sc) (norm_square_fixed p sb) ct
  obtain ⟨_,tt⟩ := p.product ft.1 ft.1
  obtain ⟨_,jj⟩ := p.product dbl.1 dbl.1
  obtain ⟨_,dd⟩ := p.product sum.1 sum.1
  exact (Range.sq_order p anc ab (square_sum p anc sh sh dbl) (square_sum p anc sb sc sum)
    jj dd).mp ⟨_,⟨t,t,ft,tt⟩,fr_gap p ab bc hh sum dbl ct jj tt dd⟩

/-- Equality in the sum bound determines both factors. -/
theorem fr_least_eq (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sb : SquareValue Q e f b) (sh : SquareValue Q e f h)
    (bc : Times Q e f b c a) (hh : Times Q e f h h a)
    (sum : Plus Q e f b c d) (dbl : Plus Q e f h h j) :
    j = d ↔ b = h ∧ c = h := by
  have op := Seed.moves p.incidence p.moves
  constructor
  · intro eq
    subst d
    obtain ⟨t,ct⟩ := op.solve p.origin (product_axes bc).2 (product_axes bc).1
    have rt := ((p.incidence.projective_plus p.moves _ _ _).mpr ct).2.1
    obtain ⟨_,tt⟩ := p.product rt rt
    obtain ⟨_,jj⟩ := p.product dbl.1 dbl.1
    have z := (norm_equal p (fr_gap p ab bc hh sum dbl ct jj tt jj)).mp rfl
    have ot : Origin Q t := by
      rcases p.split rt with zero|live
      · exact zero
      exact False.elim (p.product_nonzero live live tt z)
    obtain rfl := (norm_equal p ct).mpr ot
    have le := norm_refl p (product_axis hh)
    have eh := norm_antisymm p ((Range.sq_order p anc ab sb sh bc hh).mp le)
      ((Range.sq_order p anc ab sh sb hh bc).mp le)
    exact ⟨eh,eh⟩
  · rintro ⟨rfl,rfl⟩
    exact op.single p.origin dbl sum

#print axioms fr_gap
#print axioms fr_least
#print axioms fr_least_eq
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
