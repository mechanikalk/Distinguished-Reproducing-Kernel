import ActionRows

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

namespace ActionFrame
open SymReturn
open ExtensionTest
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

variable {F : X → X → X}

theorem endpoint_axis (r : ReturnsAt K e f o) (tr : MotionTest.Trace (Links K) e U)
    (l : Left K e U o e a) : Radial (Links K) e a :=
  (r.spine.aligned_axis _).mp (contact_orbit tr l).aligned

theorem report_run (r : ReturnsAt K e f o) (h : Focus K e o) (p : Partner K e v) :
    ∃ U, MotionTest.Trace (Links K) e U ∧ (∃ a, Left K e U o e a) ∧
      ∀ a, Left K e U o e a → a=v ∨ Links K v a := by
  obtain ⟨U,tr,⟨a,_,l,_⟩,test⟩ := in_place h p.aligned
  refine ⟨U,tr,⟨a,l⟩,?_⟩
  intro x hx
  obtain ⟨b,rb,m⟩ := Marks.total r.source.diagonal.tests (endpoint_axis r tr hx)
  have edge := m.resolve_right (fun q => (survives_unit r hx).1 q.1)
  have pb := (report_axis (in_place h ((r.spine.aligned_axis b).mpr rb))).resolve_left
    (fun eq => r.spine.origin x (links_swap (eq ▸ edge)))
  rcases test x b hx pb edge with eq|eq|eq
  · exact .inl eq
  · exact .inr (eq ▸ links_swap edge)
  exact (p.live r.spine.unit (eq.symm ▸ r.spine.origin)).elim

theorem regular (r : ReturnsAt K e f o) (h : Focus K e o) : GermInvariant K e o := by
  obtain ⟨U,tr,⟨a,ha⟩,test⟩ := report_run r h (pair_self K e)
  apply pinned_germ r tr ha
  intro b hb
  have ra := endpoint_axis r tr ha
  have rb := endpoint_axis r tr hb
  have ia := (unit_at r ra (survives_unit r ha).1).mp ha
  have ib := (unit_at r rb (survives_unit r hb).1).mp hb
  rcases test a ha with za|za <;> rcases test b hb with zb|zb
  · exact zb.trans za.symm
  · exact False.elim (edge_apart r tr (za ▸ ia) ib zb)
  · exact False.elim (edge_apart r tr (zb ▸ ib) ia za)
  exact Marks.unique r.source.diagonal.tests (.inl rfl) rb ra (.inl zb) (.inl za)

theorem coverage (r : ReturnsAt K e f o) (h : Focus K e o)
    (rx : Radial (Links K) e x) (ry : Radial (Links K) e y) (q : Links K x y) :
    (∃ U, PairedRun (Links K) e f U ∧ Intersects (Links K) e U x) ∨
    (∃ U, PairedRun (Links K) e f U ∧ Intersects (Links K) e U y) := by
  have d := r.source.diagonal.tests
  have p := (report_axis (in_place h ((r.spine.aligned_axis x).mpr rx))).resolve_left
    (fun eq => r.spine.origin y (eq ▸ q))
  obtain ⟨U,tr,⟨a,l⟩,test⟩ := report_run r h p
  have run := (axis_run d).mp ((trace_iff d).mp tr)
  have ra := endpoint_axis r tr l
  have hit := (unit_at r ra (survives_unit r l).1).mp l
  rcases test a l with eq|edge
  · exact .inl ⟨U,run,eq ▸ hit⟩
  have eq := Marks.unique d rx ra ry (.inl edge) (.inl q)
  exact .inr ⟨U,run,eq ▸ hit⟩

theorem meets (r : ReturnsAt K e f o) (h : Focus K e o)
    (next : ∀ U, MotionTest.Trace (Links K) e U →
      ∃ j V, MotionTest.Trace (Links (Redo K e U)) j V) : Fibres.Meets (Links K) e f := by
  have d := r.source.diagonal.tests
  refine ⟨?_,fun _ _ => coverage r h,(germ_iff r).mp (regular r h)⟩
  intro U run
  obtain ⟨_,_,tr⟩ := next U ((trace_iff d).mpr ((axis_run d).mpr run))
  exact next_hit r tr

#print axioms endpoint_axis
#print axioms report_run
#print axioms regular
#print axioms coverage
#print axioms meets

end ActionFrame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
