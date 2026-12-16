import MotionLaw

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
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace MotionTest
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


/- The existence of one regular probe is completely determined by the
   centre and the infinitesimal neighbourhood. No twin function on the
   original carrier is used to construct the probe. -/
theorem unit_trace (r : ReturnsAt K e f o) (roots : CentreRoots K) :
    ∃ U, Trace (Links K) e U ∧ Intersects (Links K) e U e := by
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  obtain ⟨_,i,gi⟩ := phase_tests_iff.mp ((centre_roots_iff r.source).mp roots)
  obtain ⟨j,h⟩ := (flag_lift p).onto i
  have gj := (flag_generator_iff d (flag_tests d) j).mpr (h.symm ▸ gi)
  have full := phase_unit_realized (phase_tests_iff.mpr ⟨flag_tests d,j,gj⟩)
  obtain ⟨U,u,hit⟩ := (run_hit d (east p)).mpr full
  exact ⟨U,(trace_iff d).mpr ((axis_run d).mpr u),hit⟩

theorem roots_trace (r : ReturnsAt K e f o) (run : Trace (Links K) e U) : CentreRoots K := by
  have d := r.source.diagonal.tests
  obtain ⟨i,gi,_⟩ := ((trace_iff d).mp run).1
  exact (centre_roots_iff r.source).mpr (phase_tests_iff.mpr ⟨d,i,gi⟩)

theorem one_regular (r : ReturnsAt K e f o) :
    (∃ U, Trace (Links K) e U ∧ Regular K e U) ↔ CentreRoots K ∧ GermInvariant K e o := by
  have d := r.source.diagonal.tests
  constructor
  · rintro ⟨U,t,g⟩
    have u := (trace_iff d).mp t
    obtain ⟨_,hit,only⟩ := (regular_iff r u).mp g
    exact ⟨roots_trace r t,(germ_iff r).mpr (Escape.source_one d ((axis_run d).mp u) hit only)⟩
  rintro ⟨roots,inv⟩
  obtain ⟨U,t,hit⟩ := unit_trace r roots
  have u := (trace_iff d).mp t
  exact ⟨U,t,(regular_iff r u).mpr ⟨e,hit,fun _ h =>
    Escape.at_most_one d ((germ_iff r).mp inv) ((axis_run d).mp u) h hit⟩⟩

theorem centre_range (r : ReturnsAt K e f o) :
    RangeLaw K e o ↔ CentreRoots K ∧ Invariant K e := by
  have d := r.source.diagonal.tests
  apply (range_iff r).trans
  apply and_congr _ Iff.rfl
  constructor
  · rintro ⟨U,y,h,_⟩
    exact roots_trace r ((trace_iff d).mpr h)
  intro roots
  obtain ⟨U,t,hit⟩ := unit_trace r roots
  have u := (trace_iff d).mp t
  obtain ⟨y,seen,tag⟩ := Marks.has_track d ((axis_run d).mp u) hit
  exact ⟨U,y,u,seen,.inr tag⟩

theorem remaining (r : ReturnsAt K e f o) :
    Reproduces K e o ↔ CentreRoots K ∧ GermInvariant K e o ∧ Invariant K e ∧
      ∀ U, Trace (Links K) e U → ∃ c x y, ¬Origin (Links K) x ∧
        (Left K e U c x y ∨ Right K e U c x y) := by
  have d := r.source.diagonal.tests
  constructor
  · intro s
    obtain ⟨U,t,_⟩ := s.2
    obtain ⟨roots,inv⟩ := (centre_range r).mp (full_range r s).1
    refine ⟨roots,((one_regular r).mp ⟨U,t,s.1 U t⟩).2,inv,?_⟩
    intro V v
    have run := (trace_iff d).mp v
    obtain ⟨c,a,h⟩ := (simultaneous r run).mpr (regular_hit r (s.1 V v))
    exact ⟨c,e,a,r.spine.unit,.inl h⟩
  rintro ⟨roots,germ,inv,each⟩
  have reg (U) (t : Trace (Links K) e U) : Regular K e U := by
    have run := (trace_iff d).mp t
    obtain ⟨c,x,y,nx,side⟩ := each U t
    have hit : ∃ z, Intersects (Links K) e U z := by
      rcases side with l|b
      · obtain ⟨z,_,_,_,_,_,_,_,w⟩ := persist_left r l nx
        exact ⟨z,w⟩
      obtain ⟨z,_,_,_,_,_,_,_,w⟩ := persist_right r b nx
      exact ⟨z,w⟩
    obtain ⟨z,h⟩ := hit
    exact (regular_iff r run).mpr ⟨z,h,fun _ a =>
      Escape.at_most_one d ((germ_iff r).mp germ) ((axis_run d).mp run) a h⟩
  obtain ⟨U,t,_⟩ := unit_trace r roots
  exact ⟨reg,U,t,(rebase_iff r t (reg U t)).mpr ((centre_range r).mpr ⟨roots,inv⟩)⟩

#print axioms unit_trace
#print axioms roots_trace
#print axioms one_regular
#print axioms centre_range
#print axioms remaining
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
