import ReturnSeed
import ReturnApart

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

namespace SymReturn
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

/- A trace reports on a motion of the marked point. Its persistent
   images only need to be incident to the target or equal to it.
   No side of the alternatives is specified for any image. -/
def Restart (F : X → X → X) (e f o : X) :=
  let K := Entries F
  LocalReturn F e f o ∧
  (∀ M N v, LinkedPair K M N → M e v →
      ∃ U, MotionTest.Trace (Links K) e U ∧ (∃ a, Left K e U o e a) ∧
        ∀ b, Left K e U o e b → b=v ∨ Links K v b) ∧
  ∀ U, MotionTest.Trace (Links K) e U → ∃ j V, MotionTest.Trace (Links (Redo K e U)) j V

theorem orbit_report (r : ReturnsAt (Entries F) e f o) (cp : Copies F e o t) :
    let K := Entries F
    ∀ M N v, LinkedPair K M N → M e v →
      ∃ U, MotionTest.Trace (Links K) e U ∧ (∃ a, Left K e U o e a) ∧
        ∀ b, Left K e U o e b → b=v ∨ Links K v b := by
  intro K M N v g mv
  have rv := (pin_image r.spine g mv mv).1
  have nv := fun z => r.spine.unit ((g.zero mv).mpr z)
  obtain ⟨y,ry,tag⟩ := Marks.total r.source.diagonal.tests rv
  have edge := tag.resolve_right (fun q => nv q.1)
  obtain ⟨U,a,read,either,sole⟩ :=
    (SymmetryTest.axis_iff F r).mp (pair_rows_all r cp) v y rv ry ((zero_cell F r v y).mpr edge)
  refine ⟨U,(readout_iff F r).mp read,⟨a,(sole a).mpr rfl⟩,?_⟩
  intro b hb
  rw [(sole b).mp hb]
  rcases either with h|h
  · exact .inl h
  exact .inr (h.symm ▸ edge)

/- For an arbitrary incident pair the orbit supplies the required
   motion. Once the germ is pinned, separation applies at every report. -/
theorem orbit_copy (r : ReturnsAt (Entries F) e f o)
    (germ : GermInvariant (Entries F) e o)
    (all : let K := Entries F
           ∀ M N v, LinkedPair K M N → M e v →
      ∃ U, MotionTest.Trace (Links K) e U ∧ (∃ a, Left K e U o e a) ∧
        ∀ b, Left K e U o e b → b=v ∨ Links K v b) :
    ∃ t, Copies F e o t := by
  obtain ⟨w,tg⟩ := redo_partner F r
  refine ⟨w,(copy_iff F r).mpr ⟨(SymmetryTest.axis_iff F r).mpr ?_,tg⟩⟩
  intro x y rx ry z
  have edge := (zero_cell F r x y).mp z
  have nx : ¬ Origin (Links (Entries F)) x := fun h => h y edge
  obtain ⟨M,N,g,mx⟩ := ((datum_axis_orbit r.datum).1 x ((r.spine.aligned_axis x).mpr rx)).resolve_left
    (fun eq => nx (eq.symm ▸ r.spine.origin))
  obtain ⟨U,tr,⟨a,ha⟩,test⟩ := all M N x g mx
  have ra := (surviving_contact F r ha).1
  have na := (survives_unit r ha).1
  have hit := (unit_at r ra na).mp ha
  refine ⟨U,a,(readout_iff F r).mpr tr,?_,OrbitTest.germ_sole F r germ tr ra na hit⟩
  exact (test a ha).imp_right (fun q => pin_column F r ra ry
    ((zero_cell F r _ _).mpr (r.spine.symmetric q))
    ((zero_cell F r _ _).mpr (r.spine.symmetric edge)))

/- Use the identity motion once. Two possible answers are separated
   by the geometry, even before we know separation in general. -/
theorem copy_by_orbit (r : ReturnsAt (Entries F) e f o) :
    let K := Entries F
    (∃ t, Copies F e o t) ↔
    ∀ M N v, LinkedPair K M N → M e v →
      ∃ U, MotionTest.Trace (Links K) e U ∧ (∃ a, Left K e U o e a) ∧
        ∀ b, Left K e U o e b → b=v ∨ Links K v b := by
  intro K
  constructor
  · exact fun ⟨_,cp⟩ => orbit_report r cp
  intro all
  obtain ⟨U,tr,⟨a,ha⟩,test⟩ := all Eq Eq e (unit_motion K) rfl
  apply orbit_copy r _ all
  apply pinned_germ r tr ha
  intro b hb
  have ra := (surviving_contact F r ha).1
  have rb := (surviving_contact F r hb).1
  have ia := (unit_at r ra (survives_unit r ha).1).mp ha
  have ib := (unit_at r rb (survives_unit r hb).1).mp hb
  rcases test a ha with za|za <;> rcases test b hb with zb|zb
  · exact zb.trans za.symm
  · exact False.elim (edge_apart r tr (za ▸ ia) ib zb)
  · exact False.elim (edge_apart r tr (zb ▸ ib) ia za)
  exact pin_column F r rb ra ((zero_cell F r _ _).mpr (r.spine.symmetric zb))
    ((zero_cell F r _ _).mpr (r.spine.symmetric za))

#print axioms copy_by_orbit
#print axioms orbit_report
#print axioms orbit_copy

end SymReturn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
