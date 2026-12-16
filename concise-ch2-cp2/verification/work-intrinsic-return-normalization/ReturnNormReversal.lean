import ReturnNormSingle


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

/-- Common reversal sends x to its opposite. This predicate uses
    the table alone and does not name an axis or a scalar. -/
def nr_reversal (K : X → X → X → Prop) (x : X) :=
  ∃ y, HalfTurn (Links K) x y ∧
    ∀ D, Corresponds D K K → Crosses K D → ∀ z, D x z → y=z

theorem nr_reversal_iff (r : ReturnsAt K e f o) :
    nr_reversal K x ↔ ∃ y, Adjoint (Links K) e f x y ∧ Plus (Links K) e f x y o := by
  constructor
  · rintro ⟨y,half,rev⟩
    have ad := (ReturnFibre.reversal_iff r).mp rev
    exact ⟨y,ad,half_plus r.spine ad.radial half⟩
  rintro ⟨y,ad,sign⟩
  exact ⟨y,half_of_sum r.spine sign,(ReturnFibre.reversal_iff r).mpr ad⟩

theorem nr_reversal_meet (r : ReturnsAt K e f o)
    (test : ∀ x, nr_reversal K x → ¬ Origin (Links K) x → nr_meet K e x)
    (rev : nr_reversal K m) : nr_meet K e m := by
  have p := r.spine
  obtain ⟨_,ad,_⟩ := (nr_reversal_iff r).mp rev
  rcases p.split ad.radial with z|live
  · obtain rfl := p.pin z
    have re : Radial (Links K) e e := .inl rfl
    have rz : Radial (Links K) e m := zero_axis p.origin
    have add := (Seed.moves p.incidence p.moves).plus_zero re p.origin
    have pair := line_pair p rz (adjoint_zero p) (p.times_zero_left rz)
    exact (nr_meet_iff r).mpr ((ordered_heat_point r pair add).mpr
      ⟨_,unit_square p,p.unit_left re⟩)
  exact test m rev live

theorem nr_reversal_unit (r : ReturnsAt K e f o)
    (test : ∀ x, nr_reversal K x → ¬ Origin (Links K) x → nr_meet K e x)
    (rev : nr_reversal K x) (live : ¬ Origin (Links K) x) :
    ∃ i, AxialPhase (Links K) e f o i := by
  obtain ⟨p,_,_,_⟩ := geometry r
  obtain ⟨_,xi,sign⟩ := (nr_reversal_iff r).mp rev
  obtain ⟨_,ry,_,xy,yx,_⟩ := p.two_sided_inverse xi.radial live
  have revHit := PolarThermal.polar_thermal_flip r yx xi sign
  have hit := (compact_link r).mpr (p.symmetric ((compact_link r).mp revHit))
  obtain ⟨_,_,mx,ym⟩ := nr_midpoint p xi.radial ry
  obtain ⟨_,_,_,_,ad,s,_⟩ := nr_reciprocal r hit xy mx ym
  have meet := nr_reversal_meet r test ((nr_reversal_iff r).mpr ⟨_,ad,s⟩)
  obtain ⟨i,_,ph,_⟩ := (nr_thermal r hit xy mx ym).mp ((nr_meet_iff r).mp meet)
  exact ⟨i,ph⟩

#print axioms nr_reversal
#print axioms nr_reversal_iff
#print axioms nr_reversal_meet
#print axioms nr_reversal_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
