import ExtendAction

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

namespace ExtensionTest
open OrbitTest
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

variable {F : X → X → X} {d : X}

theorem pair_onto (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t)
    (u : RankTest.Readout F e o U) (hit : Intersects (Links (Entries F)) e U z) :
    let P := Links (Entries F)
    ∀ x y, (Radial P e x ∧ Radial P e y ∧ F x y=o) ↔
      ∃ c, PairAt (Entries F) e t U c x y := by
  intro P x y
  have p := r.spine
  have d := r.source.diagonal.tests
  have ops := Seed.moves p.incidence p.moves
  have run := (axis_run d).mp ((trace_iff d).mp ((readout_iff F r).mp u))
  constructor
  · rintro ⟨rx,ry,eq⟩
    obtain ⟨_,s⟩ := ops.solve p.origin (Escape.run_radial d run hit) rx
    exact ⟨_,(pair_translate r h u hit).mpr
      ⟨(p.incidence.projective_plus p.moves _ _ _).mpr (ops.commute p.origin s),ry,eq⟩⟩
  rintro ⟨_,g⟩
  exact pair_label r h u g

theorem pair_domain (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t)
    (u : RankTest.Readout F e o U) (hit : Intersects (Links (Entries F)) e U z)
    (rc : Radial (Links (Entries F)) e c) :
    (∃ x y, PairAt (Entries F) e t U c x y) ↔
      ¬ Projective.plus (Links (Entries F)) e c z o := by
  have p := r.spine
  have d := r.source.diagonal.tests
  have ops := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  constructor
  · rintro ⟨x,y,g⟩ co
    have cx := ((pair_translate r h u hit).mp g).1
    have eq := ops.single p.origin ((plus _ _ _).mp co) ((plus _ _ _).mp cx)
    exact (survives_unit r g.1).1 (eq ▸ p.origin)
  intro good
  have run := (axis_run d).mp ((trace_iff d).mp ((readout_iff F r).mp u))
  obtain ⟨x,s⟩ := ops.sum_exists p.origin rc (Escape.run_radial d run hit)
  have nx : ¬ Origin (Links (Entries F)) x := fun q => good (p.pin q ▸ (plus _ _ _).mpr s)
  obtain ⟨y,ry,tag⟩ := Marks.total d s.1
  exact ⟨x,y,(pair_translate r h u hit).mpr ⟨(plus _ _ _).mpr s,ry,
    (zero_cell F r x y).mpr (tag.resolve_right (fun b => nx b.1))⟩⟩

theorem missing_offset (r : ReturnsAt (Entries F) e f o) (h : Copies F e o t)
    (u : RankTest.Readout F e o U) (hit : Intersects (Links (Entries F)) e U z) :
    let P := Links (Entries F)
    ∃ d, Radial P e d ∧ Projective.plus P e d z o ∧
      ∀ c, Radial P e c → ((∃ x y, PairAt (Entries F) e t U c x y) ↔ c ≠ d) := by
  intro P
  have p := r.spine
  have ops := Seed.moves p.incidence p.moves
  have a := r.source.diagonal.tests
  have plus := p.incidence.projective_plus p.moves
  have run := (axis_run a).mp ((trace_iff a).mp ((readout_iff F r).mp u))
  obtain ⟨d,dz⟩ := ops.solve p.origin (Escape.run_radial a run hit) (zero_axis p.origin)
  have out := (plus _ _ _).mpr (ops.commute p.origin dz)
  refine ⟨d,out.1,out,?_⟩
  intro c rc
  apply (pair_domain r h u hit rc).trans
  exact ⟨fun no eq => no (eq.symm ▸ out),
    fun ne cz => ne (ops.cancel p.origin (ops.commute p.origin ((plus _ _ _).mp cz)) dz)⟩

#print axioms pair_onto
#print axioms pair_domain
#print axioms missing_offset
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
