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


/- A meeting at the origin puts every other meeting of the same
   source in all positive balls. This needs no separation principle. -/
theorem small_at_origin (p : Spine Q e f o) (m : Mobile Q e f i) (src : Source Q e U)
    (a : Intersects Q e U o) (b : Intersects Q e U x) : Continuity.Small Q e f x := by
  have end₀ := (intersection_iff m src.2.1 src.2.2).mp a
  have end₁ := (intersection_iff m src.2.1 src.2.2).mp b
  have rx := map_end_axis m src.2.2 src.2.1 end₁
  intro t ht
  obtain ⟨_,pr,k⟩ := close_chain m rx ht
  obtain ⟨_,mj,u,v⟩ := take_sample m (both_tails m (at_end end₁ pr) (at_end end₀ pr))
  obtain ⟨_,val⟩ := map_live_term src.2.2 mj
  exact (still_ball m p.origin ht).mp (k (u _ val) (v _ val))

/- The unit and its incident axial partner have equal norms. Neither
   can be a second meeting of a trace meeting the origin. -/
theorem origin_apart (r : ReturnsAt K e f o) (t : MotionTest.Trace (Links K) e U)
    (a : Intersects (Links K) e U o) (b : Intersects (Links K) e U x)
    (ext : x=e ∨ Links K e x) : False := by
  have d := r.source.diagonal.tests
  have p := r.spine
  have q := flag_spine p
  have anc := (flag_tests d).1.geometry.anchor
  have m := twin_mobile (flag_tests d) (flag_twin d)
  have run := (axis_run d).mp ((trace_iff d).mp t)
  obtain ⟨src,get⟩ := run_lift d run
  have zero := (get (center p)).mpr a
  apply unit_not_small q anc m
  rcases ext with rfl|edge
  · exact small_at_origin q m src zero ((get (east p)).mpr b)
  obtain ⟨v,rfl⟩ := (flag_lift p).onto x
  have hit := (get v).mpr b
  have rv := map_end_axis m src.2.2 src.2.1 ((intersection_iff m src.2.1 src.2.2).mp hit)
  obtain ⟨_,hz,add⟩ := (anchor_edge q.incidence q.moves anc rv).mp edge
  have small := small_at_origin q m src zero hit
  exact fun _ ht => bound_opp m (small _ ht) ⟨_,hz,m.panel.moves.commute hz add⟩

#print axioms small_at_origin
#print axioms origin_apart
end OrbitTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
