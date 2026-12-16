import ReturnInteriorMean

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

/-- If the new radius reaches the cap and the second old radius
    lies below or at the cap, the first old radius must reach it too. -/
theorem it_cap_reflect (r : ReturnsAt K e f o) (xy : K x y u) (zw : K z w v)
    (ah : K a h s) (ha : K h a t) (same : SameProbes (Links K) u v s t)
    (le2 : Range.Precedes K v b) (ge : Range.Precedes K b s) :
    Range.Precedes K b u := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  rcases point_origin_split p b with zero | live
  · exact (Range.least r).mpr zero u
  obtain ⟨_,_,_,_,uu,vv,ss,ij,kk⟩ := it_mean_product r xy zw ah ha same
  obtain ⟨_,_,bb,_⟩ := pair_value p b b
  obtain ⟨_,ib⟩ := p.product uu.1 bb.1
  obtain ⟨_,bb'⟩ := p.product bb.1 bb.1
  have sb := diagonal_square p anc bb
  have nb := (diagonal_live p bb).mp live
  apply (Range.radius_iff r bb uu).mpr
  apply (norm_mul_iff p (unit_central ab) sb nb bb' (ab ib)).mp
  exact norm_trans p anc
    ((Range.sq_order p anc ab sb (diagonal_square p anc ss) bb' kk).mpr
      ((Range.radius_iff r bb ss).mp ge))
    (norm_mul p (unit_central ab) (diagonal_square p anc uu) ij ib ((Range.radius_iff r vv bb).mp le2))

/-- One strict input suffices for strictness of the common bound.
    No order comparison of the two inputs is needed. -/
theorem it_strict (r : ReturnsAt K e f o) (xy : K x y u) (zw : K z w v)
    (ah : K a h s) (ha : K h a t) (same : SameProbes (Links K) u v s t)
    (le1 : Range.Precedes K u b) (le2 : Range.Precedes K v b) (lt1 : ¬ Range.Precedes K b u) :
    Range.Precedes K s b ∧ ¬ Range.Precedes K b s :=
  ⟨it_cap r xy zw ah ha same le1 le2,
    fun ge => lt1 (it_cap_reflect r xy zw ah ha same le2 ge)⟩

#print axioms it_cap_reflect
#print axioms it_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
