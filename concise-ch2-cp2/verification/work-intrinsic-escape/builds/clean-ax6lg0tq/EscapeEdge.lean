import EscapeCell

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

namespace Escape
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

theorem reached (r : ReturnsAt K e f o) (ry : Radial (Links K) e y) (rx : Radial (Links K) e x)
    (edge : Links K y x) (rep : Replayed K e f y x) :
    ∃ U, PairedRun (Links K) e f U ∧ Intersects (Links K) e U x ∧
      ∀ z, Intersects (Links K) e U z → z=x := by
  obtain ⟨⟨U,a,run,k,z,hit,t⟩,only⟩ := rep
  obtain ⟨b,eq⟩ := only U run
  obtain rfl := (eq a).mp ⟨z,hit,t⟩
  refine ⟨_,run,same_entry r rx ry edge run hit k t ▸ hit,?_⟩
  intro w meet
  obtain ⟨v,kv⟩ := table_value r y w
  obtain rfl := (eq v).mp ⟨w,meet,kv⟩
  exact same_entry r rx ry edge run meet k kv

theorem source_one (d : DualTests Q e f o) (run : PairedRun Q e f U)
    (hit : Intersects Q e U x) (unique : ∀ z, Intersects Q e U z → z=x) :
    ∀ z, Intersects Q e (Basis.Still Q e e) z → z=e := by
  have p := d.1.geometry.spine
  have l := flag_lift p
  have m := twin_mobile (flag_tests d) (flag_twin d)
  obtain ⟨z,rfl⟩ := l.onto x
  obtain ⟨s,eq⟩ := run_lift d run
  apply (unit_alone_iff d).mpr
  exact sight_separated m s.2.1 s.2.2 ⟨z,(eq z).mpr hit,
    fun w hw => (l.single (run_radial d run hit) (unique _ ((eq w).mp hw)).symm).symm⟩

theorem from_one_row (r : ReturnsAt K e f o) (ry : Radial (Links K) e y)
    (rx : Radial (Links K) e x) (edge : Links K y x) (rep : Replayed K e f y x) :
    let P := Links K
    (∀ U, PairedRun P e f U → ∃ z, Intersects P e U z) ∧
    ∀ z, Intersects P e (Basis.Still P e e) z → z=e := by
  intro P
  obtain ⟨U,run,hit,one⟩ := reached r ry rx edge rep
  refine ⟨?_,source_one r.source.diagonal.tests run hit one⟩
  intro V v
  obtain ⟨b,eq⟩ := rep.2 V v
  obtain ⟨z,h,_⟩ := (eq b).mpr rfl
  exact ⟨_,h⟩

theorem force_meets (r : ReturnsAt K e f o) (h : EdgeReturn K e f) :
    Fibres.Meets (Links K) e f := by
  have g := r.source.diagonal.tests.1.geometry
  have s := g.spine
  obtain ⟨_,v,_,rv,_,ve⟩ := g.anchor
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨exist,unit⟩ := (h v e rv re ve).elim (from_one_row r rv re ve)
    (from_one_row r re rv (s.symmetric ve))
  refine ⟨exist,?_,unit⟩
  intro x y rx ry edge
  rcases h x y rx ry edge with a|a
  · obtain ⟨U,run,t,_⟩ := reached r rx ry edge a
    exact .inr ⟨U,run,t⟩
  obtain ⟨U,run,t,_⟩ := reached r ry rx (s.symmetric edge) a
  exact .inl ⟨U,run,t⟩

#print axioms reached
#print axioms source_one
#print axioms from_one_row
#print axioms force_meets
end Escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
