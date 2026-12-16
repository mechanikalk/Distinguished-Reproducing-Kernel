import PositiveBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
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

theorem positive_skew_unit (r : ReturnsAt K e f o) (em : Plus (Links K) e f e m o)
    (ee : K e e d) : K e m o ∧ K m e o ∧ K m m d := by
  obtain ⟨p,_,_,ag⟩ := geometry r
  obtain ⟨adj,mm⟩ := ReversalAxis.antipode_data p em
  have me := p.unit_pair adj.radial
  have zz := (p.incidence.projective_times p.moves _ _ _).mpr
    (p.times_zero_left (zero_axis p.origin))
  have zero : K m e o := (ag _ _ _).mpr
    ⟨o,⟨m,me,(p.incidence.projective_plus p.moves _ _ _).mpr em⟩,o,zz,zz⟩
  exact ⟨Range.copy_entry r zero me (line_pair p (.inl rfl) adj (p.unit_left adj.1)),
    zero,Range.copy_entry r ee (p.unit_pair (.inl rfl)) (line_pair p adj.radial adj mm)⟩

/-- On opposite inputs the two cross terms cancel in the shifted product. -/
theorem positive_skew_product (p : Spine Q e f o) (opp : Plus Q e f i j o)
    (ij : Times Q e f i j c) (ix : Plus Q e f i e x)
    (jy : Plus Q e f j e y) (cz : Plus Q e f c e z) : Times Q e f x y z := by
  have op := Seed.moves p.incidence p.moves
  have ri := (product_axes ij).1
  obtain ⟨_,iy⟩ := p.product ri jy.1
  obtain ⟨_,xy⟩ := p.product ix.1 jy.1
  have left := p.left_dist jy ij (p.unit_right ri) iy
  have sum := p.plus_medial left (op.commute p.origin jy) cz opp (op.plus_zero cz.1 p.origin)
  exact op.single p.origin (p.right_dist ix iy (p.unit_left jy.1) xy) sum ▸ xy

/-- Opposite adjoints exchange the two readings at the signed unit marks.
    Their product is the diagonal reading at the original input. -/
theorem positive_skew_pair (r : ReturnsAt K e f o)
    (ad : Adjoint (Links K) e f i j) (opp : Plus (Links K) e f i j o)
    (em : Plus (Links K) e f e m o) (ii : K i i a) :
    ∃ u v, K i e u ∧ K j e v ∧ K i m v ∧ K j m u ∧ K e i v ∧ K e j u ∧
      Times (Links K) e f v u a := by
  obtain ⟨p,_,comm,ag⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have adj := (ReversalAxis.antipode_data p em).1
  have neg {s t : X} (rs : Radial (Links K) e s) (st : Plus (Links K) e f s t o) :
      Projective.pairing (Links K) e s m t := by
    obtain ⟨_,sm⟩ := p.product rs adj.1
    have eq := op.cancel p.origin
      (p.left_dist em (p.unit_right rs) sm (p.times_zero_right rs)) st
    exact line_pair p rs adj (eq ▸ sm)
  obtain ⟨u,_,ie,_⟩ := compact_value p i e
  obtain ⟨v,_,je,_⟩ := compact_value p j e
  have ku := (ag _ _ _).mpr ie
  have kv := (ag _ _ _).mpr je
  have pi := p.unit_pair ad.radial
  have pj := p.unit_pair ad.1
  refine ⟨u,v,ku,kv,Range.copy_entry r kv pj (neg ad.radial opp),
    Range.copy_entry r ku pi (neg ad.1 (op.commute p.origin opp)),
    Range.copy_entry r kv pj (line_pair p (.inl rfl) ad (p.unit_left ad.1)),
    Range.copy_entry r ku pi (line_pair p (.inl rfl) (ad.reverse p) (p.unit_left ad.radial)),?_⟩
  obtain ⟨_,ij⟩ := p.product ad.radial ad.1
  obtain ⟨_,ix⟩ := op.sum_exists p.origin ad.radial (b:=e) (.inl rfl)
  obtain ⟨_,jy⟩ := op.sum_exists p.origin ad.1 (b:=e) (.inl rfl)
  obtain ⟨_,cz⟩ := op.sum_exists p.origin (product_axis ij) (b:=e) (.inl rfl)
  have xy := positive_skew_product p opp ij ix jy cz
  exact cube_product p comm (comm xy) (extract_cube p pj jy je) (extract_cube p pi ix ie)
    (extract_cube p (line_pair p ad.radial ad ij) cz ((ag _ _ _).mp ii))

#print axioms positive_skew_unit
#print axioms positive_skew_product
#print axioms positive_skew_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
