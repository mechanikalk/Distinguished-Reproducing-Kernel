import ReturnInteriorBall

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

/-- The square of the new squared radius is the product of the two
    old squared radii. The old outputs need not be related by reversal. -/
theorem it_mean_product (r : ReturnsAt K e f o) (xy : K x y u) (zw : K z w v)
    (ah : K a h s) (ha : K h a t) (same : SameProbes (Links K) u v s t) :
    ∃ i j k l, Projective.pairing (Links K) e u u i ∧ Projective.pairing (Links K) e v v j ∧
      Projective.pairing (Links K) e s s k ∧ Times (Links K) e f i j l ∧
      Times (Links K) e f k k l := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨_,fu⟩ := adjoint_exists p (lg_radial r.2 xy)
  obtain ⟨_,fv⟩ := adjoint_exists p (lg_radial r.2 zw)
  have fs := Cycle.flip r ah ha
  obtain ⟨_,uv⟩ := p.product fu.radial fv.1
  obtain ⟨_,ss⟩ := p.product fs.radial fs.radial
  have first := line_pair p fu.radial fv uv
  have second := line_pair p fs.radial (fs.reverse p) ss
  obtain rfl := (probe_equal p first second).mp same
  obtain ⟨_,vu⟩ := p.product fu.1 fv.radial
  obtain ⟨_,tt⟩ := p.product fs.1 fs.1
  obtain rfl := adjoint_unique p (fu.product p (fv.reverse p) uv (ab vu)) (fs.product p fs ss tt)
  obtain ⟨_,uu⟩ := p.product fu.radial fu.1
  obtain ⟨_,vv⟩ := p.product fv.radial fv.1
  obtain ⟨_,st⟩ := p.product fs.radial fs.1
  obtain ⟨_,ij⟩ := p.product (product_axis uu) (product_axis vv)
  have hh := product_rectangle p ab uv vu uu (ab vv) ij
  exact ⟨_,_,_,_,line_pair p fu.radial fu uu,line_pair p fv.radial fv vv,
    line_pair p fs.radial fs st,ij,product_rectangle p ab st st ss tt hh⟩

/-- A comparison read in both orders interpolates any ordered pair
    of old output radii, including zero. -/
theorem it_mean (r : ReturnsAt K e f o) (xy : K x y u) (zw : K z w v)
    (ah : K a h s) (ha : K h a t) (same : SameProbes (Links K) u v s t)
    (le : Range.Precedes K u v) : Range.Precedes K u s ∧ Range.Precedes K s v := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨_,_,_,_,uu,vv,ss,ij,kk⟩ := it_mean_product r xy zw ah ha same
  obtain ⟨_,ii⟩ := p.product uu.1 uu.1
  obtain ⟨_,jj⟩ := p.product vv.1 vv.1
  have si := diagonal_square p anc uu
  have sj := diagonal_square p anc vv
  have sk := diagonal_square p anc ss
  have order := (Range.radius_iff r uu vv).mp le
  exact ⟨(Range.radius_iff r uu ss).mpr ((Range.sq_order p anc ab si sk ii kk).mp
    (norm_mul p (unit_central ab) si ii ij order)),
    (Range.radius_iff r ss vv).mpr ((Range.sq_order p anc ab sk sj kk jj).mp
    (norm_mul p (unit_central ab) sj (ab ij) jj order))⟩

/-- Any common upper bound survives a reverse reading, without
    requiring comparability of the old radii. -/
theorem it_cap (r : ReturnsAt K e f o) (xy : K x y u) (zw : K z w v)
    (ah : K a h s) (ha : K h a t) (same : SameProbes (Links K) u v s t)
    (le1 : Range.Precedes K u b) (le2 : Range.Precedes K v b) :
    Range.Precedes K s b := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨_,_,_,_,uu,vv,ss,ij,kk⟩ := it_mean_product r xy zw ah ha same
  obtain ⟨_,_,bb,_⟩ := pair_value p b b
  obtain ⟨_,ib⟩ := p.product uu.1 bb.1
  obtain ⟨_,bb'⟩ := p.product bb.1 bb.1
  have sb := diagonal_square p anc bb
  apply (Range.radius_iff r ss bb).mpr
  apply (Range.sq_order p anc ab (diagonal_square p anc ss) sb kk bb').mp
  exact norm_trans p anc
    (norm_mul p (unit_central ab) (diagonal_square p anc uu) ij ib ((Range.radius_iff r vv bb).mp le2))
    (norm_mul p (unit_central ab) sb (ab ib) bb' ((Range.radius_iff r uu bb).mp le1))

#print axioms it_mean_product
#print axioms it_mean
#print axioms it_cap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
