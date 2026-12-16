import ReturnCutCross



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


/-- A bound is tested against every arithmetic mean of admissible
    leg spreads. It need not be a spread or a norm. -/
def kc_lower (K : X → X → X → Prop) (e f o x h : X) :=
  ∀ y d a, fr_path K e f o x y d → Plus (Links K) e f a a d →
    NormBelow (Links K) e f h a

/-- Greatest lower bound among represented scalars. No point attaining
    the bound, positivity or relation to a square root occurs here. -/
def kc_cut (K : X → X → X → Prop) (e f o x h : X) :=
  kc_lower K e f o x h ∧ ∀ b, kc_lower K e f o x b → NormBelow (Links K) e f b h

theorem kc_double (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (aa : Plus Q e f a a i) (bb : Plus Q e f b b j) :
    NormBelow Q e f i j ↔ NormBelow Q e f a b := by
  have op := Seed.moves p.incidence p.moves
  have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr aa).1
  have rb := ((p.incidence.projective_plus p.moves _ _ _).mpr bb).1
  obtain ⟨_,ee⟩ := op.sum_exists p.origin (.inl rfl) (.inl rfl)
  have s := square_sum p anc (unit_square p) (unit_square p) ee
  have n := norm_sum_live p (unit_square p) (unit_square p) p.unit ee
  obtain ⟨_,l⟩ := p.product ee.1 ra
  obtain ⟨_,g⟩ := p.product ee.1 rb
  obtain rfl := op.single p.origin (p.right_dist ee (p.unit_left ra) (p.unit_left ra) l) aa
  obtain rfl := op.single p.origin (p.right_dist ee (p.unit_left rb) (p.unit_left rb) g) bb
  exact norm_mul_iff p (unit_central ab) s n l g

theorem kc_unique (r : ReturnsAt K e f o) (ha : kc_cut K e f o x a)
    (hb : kc_cut K e f o x b) : a=b :=
  norm_antisymm r.spine (hb.2 _ ha.1) (ha.2 _ hb.1)

#print axioms kc_lower
#print axioms kc_cut
#print axioms kc_double
#print axioms kc_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
