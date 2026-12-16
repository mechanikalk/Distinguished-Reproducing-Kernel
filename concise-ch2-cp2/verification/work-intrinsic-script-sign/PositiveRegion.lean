import PositiveRegionFlag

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
variable {e f o i j k x y z a b d w u v t : X} {U : X → X → Prop}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)

open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open NativeIncidencePlane (Opposite Inverse)

/-- A single finite upper bound, chosen from the point and its report,
    suffices for the trichotomy against the unit. -/
theorem positive_region_bound (r : ReturnsAt K e f o) (h : Repeat.Reports K e o)
    (x : X) :
    ∃ z, SquareValue (Links K) e f z ∧
      ((∃ n, Mark (Links K) e n ∧ NormBelow (Links K) e f z n) → RegionChoice (Links K) x) := by
  obtain ⟨p,anc,comm,_⟩ := geometry r
  rcases contact_split p anc x with hit|miss
  · exact ⟨e,unit_square p,fun _ => .inr (.inl hit)⟩
  obtain ⟨_,rn,xx,_⟩ := pair_value p x x
  have ne := (not_congr (unit_boundary p anc xx)).mp miss
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,gap⟩ := op.solve p.origin rn (c:=e) (.inl rfl)
  have fixed := norm_fixed_gap p (norm_square_fixed p (diagonal_square p anc xx))
    (adjoint_unit p) gap
  obtain ⟨z,sz,read⟩ := positive_region_needed r h fixed
  refine ⟨z,sz,fun bound => ?_⟩
  rcases read bound with sq|⟨b,⟨_,zero,neg⟩,sq⟩
  · exact .inl ((unit_less p anc xx).mpr ⟨⟨_,sq,gap⟩,ne⟩)
  obtain ⟨_,eb⟩ := op.sum_exists p.origin (.inl rfl) (norm_square_fixed p sq).1
  have eq := p.plus_assoc gap neg eb (op.plus_zero rn zero)
  exact .inr (.inr ((unit_greater p anc comm xx).mpr ⟨⟨b,sq,eq ▸ eb⟩,ne⟩))

/-- Reports suffice. No second application of the script law is needed. -/
theorem positive_region_reports (r : ReturnsAt K e f o) (h : Repeat.Reports K e o)
    (unique : Range.Unique K) : UnitCoverage (Links K) := by
  intro x
  obtain ⟨z,sz,read⟩ := positive_region_bound r h x
  exact read ((Range.unique_bound r).mp unique z sz)

theorem positive_region_coverage (law : Repeat.Law K e f o) (unique : Range.Unique K) :
    UnitCoverage (Links K) := by
  obtain ⟨r,h,_⟩ := (Repeat.criterion K).mp law
  exact positive_region_reports r h unique

theorem positive_region_comparison (r : ReturnsAt K e f o) (h : Repeat.Reports K e o)
    (unique : Range.Unique K) : NormComparison (Links K) e f := by
  obtain ⟨p,anc,comm,_⟩ := geometry r
  exact (unit_coverage_iff p anc comm).mp (positive_region_reports r h unique)

/-- Without uniqueness, reports still rule out any point outside
    the three regions. -/
theorem positive_region_dense (r : ReturnsAt K e f o) (h : Repeat.Reports K e o)
    (x : X) : ¬ ¬ RegionChoice (Links K) x := by
  obtain ⟨_,sz,read⟩ := positive_region_bound r h x
  exact fun no => Release.bound_mark_reports r h sz (fun b => no (read b))

theorem positive_region_boundary (r : ReturnsAt K e f o) (h : Repeat.Reports K e o)
    (x : X) :
    ContactUnit (Links K) x ↔ ¬ UnitInterior (Links K) x ∧ ¬ UnitExterior (Links K) x := by
  obtain ⟨p,anc,_⟩ := geometry r
  constructor
  · exact fun hit => ⟨fun inside => unit_no_contact p anc inside hit,fun outside => outside.2 hit⟩
  rintro ⟨l,g⟩
  rcases contact_split p anc x with hit|miss
  · exact hit
  exact (positive_region_dense r h x (fun a => a.elim l (fun b => b.elim miss g))).elim

#print axioms positive_region_bound
#print axioms positive_region_reports
#print axioms positive_region_coverage
#print axioms positive_region_comparison
#print axioms positive_region_dense
#print axioms positive_region_boundary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
