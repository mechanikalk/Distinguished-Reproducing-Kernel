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


/- The centre supplies a generator for the constant zero graph.  Its
   intersection at zero needs no endpoint uniqueness hypothesis. -/
theorem stationary_zero (m : Mobile Q e f i) (ho : Origin Q o) (gj : Generator Q e j) :
    Continuity.Realized Q e o := by
  have turn := (generator_iff m).mp gj
  refine ⟨Basis.Still Q e o,⟨⟨j,gj,turn.still_printed ho⟩,turn.still_fast ho,
    Basis.still_live Q e o⟩,?_⟩
  rintro u mu _ ⟨_,rfl⟩
  obtain ⟨_,rad,_⟩ := radius_exists m mu
  exact ⟨_,_,rad,.inl rfl,.inl rfl⟩

theorem zero_trace (r : ReturnsAt K e f o) (h : CentreRoots K) :
    ∃ U, MotionTest.Trace (Links K) e U ∧ Intersects (Links K) e U o := by
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  obtain ⟨_,i,gi⟩ := phase_tests_iff.mp ((centre_roots_iff r.source).mp h)
  obtain ⟨j,eq⟩ := (flag_lift p).onto i
  have gj := (flag_generator_iff d (flag_tests d) j).mpr (eq.symm ▸ gi)
  have m := twin_mobile (flag_tests d) (flag_twin d)
  have full := stationary_zero m (flag_spine p).origin gj
  obtain ⟨U,u,hit⟩ := (run_hit d (center p)).mpr full
  exact ⟨U,(trace_iff d).mpr ((axis_run d).mpr u),hit⟩

theorem common_zero_germ (r : ReturnsAt K e f o) (h : CentreRoots K)
    (sep : ∀ U x, MotionTest.Trace (Links K) e U → Intersects (Links K) e U o →
      Intersects (Links K) e U x → x=o) : GermInvariant K e o := by
  have d := r.source.diagonal.tests
  obtain ⟨U,t,a⟩ := zero_trace r h
  have run := (axis_run d).mp ((trace_iff d).mp t)
  exact (germ_iff r).mpr (Escape.source_one d run a (fun x => sep U x t a))

#print axioms stationary_zero
#print axioms zero_trace
#print axioms common_zero_germ
end OrbitTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
