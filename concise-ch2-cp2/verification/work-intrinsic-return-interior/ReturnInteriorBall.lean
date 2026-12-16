import ReturnForcedRun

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

/-- Strict interior is visible in the five-entry comparison of rows. -/
theorem fi_raw (r : ReturnsAt K e f o) (x : X) :
    UnitInterior (Links K) x ↔ Range.Precedes K x e ∧ ¬ Range.Precedes K e x :=
  rg_ball r

/-- Strict exterior has the reverse test, even when some radii are
    incomparable with the unit. -/
theorem fi_out (r : ReturnsAt K e f o) (x : X) :
    UnitExterior (Links K) x ↔ Range.Precedes K e x ∧ ¬ Range.Precedes K x e := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨b,_,xx,_⟩ := pair_value p x x
  have ee := p.unit_pair (show Radial (Links K) e e from .inl rfl)
  apply (unit_greater p anc ab xx).trans
  constructor
  · rintro ⟨ge,ne⟩
    exact ⟨(Range.radius_iff r ee xx).mpr ge,
      fun le => ne (norm_antisymm p ((Range.radius_iff r xx ee).mp le) ge)⟩
  rintro ⟨ge,gt⟩
  refine ⟨(Range.radius_iff r ee xx).mp ge,?_⟩
  intro eq
  subst b
  exact gt ((Range.radius_iff r xx ee).mpr (norm_refl p (.inl rfl)))

/-- The squared radius of an axial square is the square of its old
    squared radius, with no restriction to self-adjoint inputs. -/
theorem fi_square_radius (r : ReturnsAt K e f o) (sq : Times (Links K) e f s s d) :
    ∃ a b, Projective.pairing (Links K) e s s a ∧ Projective.pairing (Links K) e d d b ∧
      Times (Links K) e f a a b := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨_,adj⟩ := adjoint_exists p (product_axes sq).1
  obtain ⟨_,dual⟩ := p.product adj.1 adj.1
  obtain ⟨_,sa⟩ := p.product adj.radial adj.1
  obtain ⟨_,aa⟩ := p.product (product_axis sa) (product_axis sa)
  have prod := product_rectangle p ab sq dual sa sa aa
  exact ⟨_,_,line_pair p adj.radial adj sa,
    line_pair p (product_axis sq) (adj.product p adj sq dual) prod,aa⟩

/-- Simultaneous squaring both preserves and reflects the order of
    any two axial radii in the original comparison table. -/
theorem fi_square_order (r : ReturnsAt K e f o) (sq : Times (Links K) e f s s d)
    (sq' : Times (Links K) e f t t h) :
    Range.Precedes K d h ↔ Range.Precedes K s t := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨_,_,ss,dd,aa⟩ := fi_square_radius r sq
  obtain ⟨_,_,tt,hh,bb⟩ := fi_square_radius r sq'
  exact (Range.radius_iff r dd hh).trans ((Range.sq_order p anc ab
    (diagonal_square p anc ss) (diagonal_square p anc tt) aa bb).trans
    (Range.radius_iff r ss tt).symm)

theorem fi_closed (r : ReturnsAt K e f o) (sq : Times (Links K) e f s s d) :
    Range.Precedes K d e ↔ Range.Precedes K s e :=
  fi_square_order r sq (r.spine.unit_left (.inl rfl))

theorem fi_open (r : ReturnsAt K e f o) (sq : Times (Links K) e f s s d) :
    UnitInterior (Links K) d ↔ UnitInterior (Links K) s :=
  (fi_raw r d).trans ((and_congr (fi_closed r sq)
    (not_congr (fi_square_order r (r.spine.unit_left (.inl rfl)) sq))).trans (fi_raw r s).symm)

theorem fi_exterior (r : ReturnsAt K e f o) (sq : Times (Links K) e f s s d) :
    UnitExterior (Links K) d ↔ UnitExterior (Links K) s :=
  (fi_out r d).trans ((and_congr (fi_square_order r (r.spine.unit_left (.inl rfl)) sq)
    (not_congr (fi_closed r sq))).trans (fi_out r s).symm)

#print axioms fi_raw
#print axioms fi_out
#print axioms fi_square_radius
#print axioms fi_square_order
#print axioms fi_closed
#print axioms fi_open
#print axioms fi_exterior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
