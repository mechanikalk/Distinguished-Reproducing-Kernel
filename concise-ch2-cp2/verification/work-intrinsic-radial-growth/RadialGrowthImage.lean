import RadialGrowthPolar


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

/-- The original compact diagonal is a hyperbolic diagonal strictly
    inside the ball. The radius is compact quadrance from the origin. -/
theorem rg_image (r : ReturnsAt K e f o) (kx : K x x a)
    (met : Projective.metric (Links K) e true o x b t)
    (yy : Projective.pairing (Links K) e y y b) :
    UnitInterior (Links K) y ∧ Range.Precedes K y e ∧ ¬ Range.Precedes K e y ∧
      Dual (Links K) e false y y a := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have re : Radial (Links K) e e := .inl rfl
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  obtain ⟨_,nt,_⟩ := compact_ratio p anc (unit_central ab) xx met
  obtain ⟨_,st,add⟩ := norm_compact p anc ab met
  have gap := m.commute p.origin add
  have le : NormBelow (Links K) e f b e := ⟨t,st,gap⟩
  have ne : b≠e := by
    intro h
    subst b
    have eq := m.cancel p.origin (m.plus_zero re p.origin) gap
    exact nt (eq ▸ p.origin)
  have ord := Range.radius_iff r yy (p.unit_pair re)
  refine ⟨(unit_less p anc yy).mpr ⟨le,ne⟩,ord.mpr le,?_,?_⟩
  · exact fun ge => ne (norm_antisymm p le ((Range.radius_iff r (p.unit_pair re) yy).mp ge))
  have ra := (norm_square_fixed p (Temperature.diagonal r kx).1).1
  obtain ⟨l,ct,inv⟩ := Range.spread_cube r (r.1.1 o) kx (r.1.1 x) met
    (p.unit_pair re) (p.unit_left ra)
  exact ⟨t,⟨b,yy,(p.incidence.projective_plus p.moves _ _ _).mpr gap⟩,
    l,ct,.inr ((p.incidence.projective_times p.moves _ _ _).mpr inv)⟩

/-- The realizing point can also be required perpendicular to x. -/
theorem rg_diagonal (r : ReturnsAt K e f o) (kx : K x x a) :
    ∃ y b t, Projective.metric (Links K) e true o x b t ∧
      Projective.pairing (Links K) e y y b ∧ Projective.pairing (Links K) e x y o ∧
      UnitInterior (Links K) y ∧ Range.Precedes K y e ∧ ¬ Range.Precedes K e y ∧
      Dual (Links K) e false y y a := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨b,t,met,_⟩ := (signed_domains p anc o x).1
  obtain ⟨y,yy,perp⟩ := perpendicular_square p anc x (norm_compact p anc ab met).1
  exact ⟨y,b,t,met,yy,perp,rg_image r kx met yy⟩

#print axioms rg_image
#print axioms rg_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
