import SymEntry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- A zero of the polar partner provides a readout ending on one of
   the two incident axial points. No existence of limits elsewhere is used. -/
theorem row_seen (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : PreservesRows F e o) :
    ∀ x, Radial (Links (Entries F)) e x → ¬ Origin (Links (Entries F)) x →
      MotionTest.Seen (Links (Entries F)) e x := by
  have d := r.source.diagonal.tests
  intro x rx nx
  obtain ⟨y,ry,t⟩ := Marks.total d rx
  have edge := t.resolve_right (fun h => nx h.1)
  obtain ⟨U,a,h,pair,one⟩ :=
    (SymmetryTest.axis_iff F r).mp s x y rx ry ((zero_cell F r x y).mpr edge)
  have live := (one a).mpr rfl
  apply (seen_zero_shift d rx ry edge).mpr
  refine ⟨U,(readout_iff F r).mp h,?_⟩
  rcases pair with rfl|rfl
  · exact .inl ((unit_at r rx nx).mp live)
  exact .inr ((unit_at r ry (fun z => z x (r.spine.symmetric edge))).mp live)

/- Once infinitesimals are excluded, any existing nonzero intersection
   determines the full set of surviving unit images at the origin. -/
theorem germ_sole (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (g : GermInvariant (Entries F) e o) (t : MotionTest.Trace (Links (Entries F)) e U)
    (rx : Radial (Links (Entries F)) e x) (nx : ¬ Origin (Links (Entries F)) x)
    (h : Intersects (Links (Entries F)) e U x) :
    ∀ b, Left (Entries F) e U o e b ↔ b=x := by
  have d := r.source.diagonal.tests
  have run := (axis_run d).mp ((trace_iff d).mp t)
  intro b
  constructor
  · intro l
    have rb := (surviving_contact F r l).1
    have hit := (unit_at r rb (survives_unit r l).1).mp l
    exact Escape.at_most_one d ((germ_iff r).mp g) run hit h
  intro eq
  exact eq.symm ▸ (unit_at r rx nx).mpr h

theorem rows_iff_range (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    PreservesRows F e o ↔ GermInvariant (Entries F) e o ∧ RangeLaw (Entries F) e o := by
  have d := r.source.diagonal.tests
  have vis := (MotionTest.range_iff r).trans
    ((MotionTest.orbit_iff r).trans (MotionTest.seen_iff d).symm)
  constructor
  · intro s
    have axis := (SymmetryTest.axis_iff F r).mp s
    exact ⟨(axis_roots F r axis).2,vis.mpr (row_seen F r s)⟩
  rintro ⟨g,all⟩
  apply (SymmetryTest.axis_iff F r).mpr
  intro x y rx ry z
  have edge := (zero_cell F r x y).mp z
  have nx : ¬ Origin (Links (Entries F)) x := fun h => h y edge
  have ny : ¬ Origin (Links (Entries F)) y := fun h => h x (r.spine.symmetric edge)
  obtain ⟨U,t,hit⟩ := (seen_zero_shift d rx ry edge).mp (vis.mp all _ rx nx)
  have run := (readout_iff F r).mpr t
  rcases hit with u|v
  · exact ⟨U,x,run,.inl rfl,germ_sole F r g t rx nx u⟩
  exact ⟨U,y,run,.inr rfl,germ_sole F r g t ry ny v⟩

theorem rows_iff_invariant (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    PreservesRows F e o ↔ CentreRoots (Entries F) ∧ GermInvariant (Entries F) e o ∧
      MotionTest.Invariant (Entries F) e := by
  apply (rows_iff_range F r).trans
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨roots,inv⟩ := (centre_range r).mp h
    exact ⟨roots,g,inv⟩
  rintro ⟨roots,g,inv⟩
  exact ⟨g,(centre_range r).mpr ⟨roots,inv⟩⟩

#print axioms row_seen
#print axioms germ_sole
#print axioms rows_iff_range
#print axioms rows_iff_invariant
end OrbitTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
