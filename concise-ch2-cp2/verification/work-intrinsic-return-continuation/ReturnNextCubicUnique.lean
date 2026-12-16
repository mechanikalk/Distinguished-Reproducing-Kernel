import ReturnNextCubicCancel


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


/-- Resolve a possible cube ambiguity by reading the same two
    comparisons again after carrying their first arguments by the
    common scale d. Only the original reference column is used. -/
theorem nx_cubic_unique (r : ReturnsAt K e f o)
    (fd : Adjoint (Links K) e f d d) (nd : ¬ Origin (Links K) d) (ne : d≠e)
    (xy : K x y u) (de : K d e u)
    (pair : Projective.pairing (Links K) e x y a)
    (zy : K z y v) (ke : K k e v)
    (scaled : Projective.pairing (Links K) e z y b)
    (da : Times (Links K) e f d a b)
    (dd : Times (Links K) e f d d k) : a=d := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  obtain ⟨a',fa⟩ := adjoint_exists p (product_axes da).2
  obtain ⟨b',db⟩ := p.product fd.1 fa.1
  have fb := fd.product p fa da (ab db)
  have fk := fd.product p fd dd dd
  obtain ⟨c,prod⟩ := p.product fa.radial fa.1
  obtain ⟨i,tr⟩ := op.sum_exists p.origin fa.radial fa.1
  obtain ⟨j,twice⟩ := op.sum_exists p.origin fd.1 fd.1
  obtain ⟨w,ic⟩ := op.sum_exists p.origin tr.1 (product_axis prod)
  have jk := nx_cubic_sum r xy de pair fa fd prod dd tr twice ic
  obtain ⟨l,dc⟩ := p.product fd.1 (product_axis prod)
  obtain ⟨m,dk⟩ := p.product fd.1 fk.1
  obtain ⟨_,dl⟩ := p.product fd.1 (product_axis dc)
  obtain ⟨_,dm⟩ := p.product fd.1 (product_axis dk)
  have bb := product_rectangle p ab da db dd prod (p.associate dd dc dl)
  have kk := p.associate dd dk dm
  obtain ⟨_,di⟩ := p.product fd.1 tr.1
  obtain ⟨_,dj⟩ := p.product fd.1 twice.1
  obtain ⟨t,il⟩ := op.sum_exists p.origin tr.1 (product_axis dc)
  obtain ⟨_,jm⟩ := op.sum_exists p.origin twice.1 (product_axis dk)
  obtain ⟨_,dt⟩ := p.product fd.1 il.1
  obtain ⟨_,dt'⟩ := p.product fd.1 jm.1
  have left := p.left_dist il di dl dt
  have right := nx_cubic_sum r zy ke scaled fb fk bb kk
    (p.left_dist tr da db di) (p.left_dist twice dd dd dj) left
  obtain rfl := op.single p.origin right (p.left_dist jm dj dm dt')
  obtain rfl := p.cancel_right nd (ab dt) (ab dt')
  obtain rfl := nx_cubic_cancel p ne ic jk dc dk il jm
  obtain rfl := op.cancel p.origin (op.commute p.origin ic) (op.commute p.origin jk)
  exact nx_cubic_double p ab prod dd tr twice

#print axioms nx_cubic_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
