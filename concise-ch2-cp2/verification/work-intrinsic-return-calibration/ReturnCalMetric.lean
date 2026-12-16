import ReturnDiagonalRecord
import ReturnDiagonalModels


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

/-- The leg from y to x gives y's own label. Its measured spread equals
    that from the origin to y. No power, scalar, temperature, phase or
    choice of roots occurs in this test. -/
def ca_leg (K : X → X → X → Prop) (o x y t : X) :=
  K y x t ∧ K y y t ∧ ∃ s, ReadS K o y s ∧ ReadS K y x s

/-- The diagonal compact height is a represented squared magnitude. -/
theorem ca_height (p : Spine Q e f o) (anc : Anchor Q e)
    (h : Projective.form Q e true x x a) : SquareValue Q e f a := by
  obtain ⟨_,pair,add⟩ := h
  exact square_sum p anc (unit_square p) (diagonal_square p anc pair)
    ((p.incidence.projective_plus p.moves _ _ _).mp add)

/-- A scalar value in the numerator can be recovered by comparing
    a spread to a base spread. -/
theorem ca_fraction (p : Spine Q e f o) (ab : Abelian Q e f)
    (ba : Times Q e f b a z) (zi : Times Q e f z i e) (ci : Times Q e f c i s) :
    Times Q e f b s e ↔ c=a := by
  obtain ⟨v,ai⟩ := p.product (product_axes ba).2 (product_axes zi).2
  have bv := mul_chain p ba ai zi
  have live := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr zi) p.unit)
  have nb := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr bv) p.unit).1
  constructor
  · intro bs
    have eq := p.cancel_right nb (ab bs) (ab bv)
    exact p.cancel_right live.2 (eq ▸ ci) ai
  intro eq
  subst c
  exact mul_chain p ba ci zi

/-- Cubic ambiguity cancels after pairing each candidate with its adjoint.
    The two comparisons suffice even when the raw cube is not injective. -/
theorem ca_numerator (r : ReturnsAt K e f o) (yx : K y x t) (yy : K y y t)
    (h : Projective.form (Links K) e true y y b)
    (v : Projective.form (Links K) e true y x u)
    (star : Projective.star (Links K) e u w)
    (prod : Projective.times (Links K) e u w c) :
    Times (Links K) e f b b c := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have fb := norm_square_fixed p (ca_height p anc h)
  have fu := (conjugate_iff p anc).mp ((projective_star_iff p).mp star)
  have uw := (p.incidence.projective_times p.moves _ _ _).mp prod
  obtain ⟨_,bb⟩ := p.product fb.1 fb.1
  obtain ⟨_,ft⟩ := adjoint_exists p (lg_radial r.2 yy)
  obtain ⟨_,tt⟩ := p.product ft.radial ft.1
  have left := Range.cube_magnitude p ab (Range.returned_form r yy h) fb bb ft tt
  have right := Range.cube_magnitude p ab (Range.returned_form r yx v) fu uw ft tt
  exact fixed_cubic p anc ab (fb.product p fb bb bb) (fu.product p (fu.reverse p) uw uw)
    left right ▸ bb

#print axioms ca_leg
#print axioms ca_height
#print axioms ca_fraction
#print axioms ca_numerator
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
