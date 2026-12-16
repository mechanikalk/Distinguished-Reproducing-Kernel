import ReturnFibreRealize
import ReturnFibreLeast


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

/-- A two-leg comparison reproduces the original overlap by multiplication.
    Its score is the sum of the two overlaps. No equality of legs is imposed. -/
def fr_path (K : X → X → X → Prop) (e f o x y d : X) :=
  ∃ t b c, ReadS K o x t ∧ ReadS K o y b ∧ ReadS K y x c ∧
    Times (Links K) e f b c t ∧ Plus (Links K) e f b c d

/-- No competing intermediate point has a strictly smaller score
    in the order of represented squared magnitudes. -/
def fr_min (K : X → X → X → Prop) (e f o x y : X) :=
  ∃ d, fr_path K e f o x y d ∧
    ∀ z j, fr_path K e f o x z j → NormBelow (Links K) e f j d → j=d

theorem fr_half (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (bc : Plus Q e f b c d) (hh : Plus Q e f h h d) (ra : Radial Q e a) :
    (NormBelow Q e f b a → NormBelow Q e f c a → NormBelow Q e f h a) ∧
    (NormBelow Q e f a b → NormBelow Q e f a c → NormBelow Q e f a h) := by
  have op := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨k,ee⟩ := op.sum_exists p.origin re re
  have sk := square_sum p anc (unit_square p) (unit_square p) ee
  have nk := norm_sum_live p (unit_square p) (unit_square p) p.unit ee
  have rh := ((p.incidence.projective_plus p.moves _ _ _).mpr hh).1
  obtain ⟨_,kh⟩ := p.product ee.1 rh
  obtain ⟨_,ka⟩ := p.product ee.1 ra
  obtain rfl := op.single p.origin hh (p.right_dist ee (p.unit_left rh) (p.unit_left rh) kh)
  have aa := p.right_dist ee (p.unit_left ra) (p.unit_left ra) ka
  exact ⟨fun ba ca => (norm_mul_iff p (unit_central ab) sk nk kh ka).mp
    (positive_below_add p anc ba ca bc aa),fun ba ca =>
    (norm_mul_iff p (unit_central ab) sk nk ka kh).mp (positive_below_add p anc ba ca aa bc)⟩

/-- Each unbalanced factorization admits a strictly better one on the same
    geometry. Both new factors are realized through a single point. -/
theorem fr_improve (r : ReturnsAt K e f o) (nx : x≠o)
    (ox : ReadS K o x t) (oy : ReadS K o y b) (yx : ReadS K y x c)
    (bc : Times (Links K) e f b c t) (sum : Plus (Links K) e f b c d) (ne : b≠c) :
    ∃ z j, fr_path K e f o x z j ∧ NormBelow (Links K) e f j d ∧ j≠d := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have cen : NormsCentral (Links K) e f := unit_central ab
  obtain ⟨sb,be⟩ := fr_interval r oy
  obtain ⟨sc,ce⟩ := fr_interval r yx
  obtain ⟨nb,nc⟩ := live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr bc)
    (fr_live r ox)
  obtain ⟨h,k,j,sh,_,hk,hj,le,lt,hh⟩ := fr_better p anc ab sb sc nb nc bc sum ne
  have he := (fr_half p anc ab sum hh (.inl rfl)).1 be ce
  have tb := norm_mul p cen sb bc (p.unit_right (product_axes bc).1) ce
  have tc := norm_mul p cen sc (ab bc) (p.unit_right (product_axes bc).2) be
  have th := (fr_half p anc ab sum hh (product_axis bc)).2 tb tc
  obtain ⟨z,oz,zx⟩ := fr_realize r nx ox sh he th hk
  exact ⟨z,j,⟨t,h,k,ox,oz,zx,hk,hj⟩,le,lt⟩

#print axioms fr_path
#print axioms fr_min
#print axioms fr_half
#print axioms fr_improve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
