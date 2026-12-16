import ReturnGrowDilateAxis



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

variable {U V : X → X → Prop}

/-- Construct a paired change of scale for which the new mark has
    squared norm two, using only the arithmetic of the old chart. -/
theorem gr_dilate_two (st : Start Q e f o) :
    ∃ U V a b, sc_pair Q U V ∧ U e a ∧ V b a ∧ Plus Q e f e e b := by
  obtain ⟨r,s⟩ := tests_return (dual_tests_start.mpr st)
  have p := (sx_table st).spine
  obtain ⟨q,anc,ab,_⟩ := geometry r
  obtain ⟨b,_,ee,sb,_⟩ := nr_two q anc ab
  obtain ⟨U,V,a,d,ea,ba⟩ := ex_draw r sb
    (norm_sum_live q (unit_square q) (unit_square q) q.unit ee)
  exact ⟨U,V,a,b,ro_pair_move s.reverse d,ea,ba,
    (p.incidence.projective_plus p.moves _ _ _).mp
      ((s.plus e e e b).mpr ((q.incidence.projective_plus q.moves _ _ _).mpr ee))⟩

/-- The old successor sends negative two to negative one.
    Under the paired change of scale these become the same point. -/
theorem gr_dilate_fixed (p : Spine Q e f o) (h : ex_joint Q e o M)
    (d : sc_pair Q U V) (ea : U e a) (ba : V b a) (ee : Plus Q e f e e b) :
    ∃ x, Radial Q a x ∧ Chain (Reverse V) (Chain M U) x x := by
  have op := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨t,bt⟩ := op.solve p.origin ee.1 (zero_axis p.origin)
  have rt := ((p.incidence.projective_plus p.moves _ _ _).mpr bt).2.1
  obtain ⟨u,et⟩ := op.sum_exists p.origin re rt
  obtain ⟨z,eu⟩ := op.sum_exists p.origin re et.1
  have eu0 : Plus Q e f e u o := (p.plus_assoc ee et bt eu).symm ▸ eu
  have tu := (ex_successor h rt).mpr ((p.incidence.projective_plus p.moves _ _ _).mpr et)
  have v := sc_swap h.1 d
  obtain ⟨x,ux⟩ := d.1.1 u
  obtain ⟨y,ty⟩ := v.1.1 t
  obtain ⟨j,ej⟩ := v.1.1 e
  have ax := p.left_dist eu0 (sc_product p d ea re ea)
    (sc_product p d ea et.1 ux) (sc_product p d ea (zero_axis p.origin) (sc_fixed p d))
  have ay := p.left_dist bt (sc_product p v ej ee.1 ba)
    (sc_product p v ej rt ty) (sc_product p v ej (zero_axis p.origin) (sc_fixed p v))
  have rx := p.parallel_axis (sc_parallel p d) (sc_fixed p d) et.1 ux
  exact ⟨x,(gr_dilate_ray h d ea x).mpr rx,t,(op.cancel p.origin ay ax) ▸ ty,u,tu,ux⟩

#print axioms gr_dilate_two
#print axioms gr_dilate_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
