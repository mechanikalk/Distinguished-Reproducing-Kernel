import ReflectTower
import ReflectAxis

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

namespace ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


def Test (F : X → X → X) (e f o : X) :=
  LocalReturn F e f o ∧ Balance (Links (Entries F)) e

theorem criterion (F : X → X → X) : Test F e f o ↔ MarkTest (Entries F) e f o := by
  constructor
  · rintro ⟨h,b⟩
    have r := (local_iff F).mp h
    obtain ⟨s,v,u⟩ := orbit_selection.mp r
    exact ⟨s,v,u,(balance_iff s.diagonal.tests).mp b⟩
  rintro ⟨s,v,u,m⟩
  exact ⟨(local_iff F).mpr (orbit_selection.mpr ⟨s,v,u⟩),
    (balance_iff s.diagonal.tests).mpr m⟩

theorem change_frame (F : X → X → X) (h : LocalReturn F e f o) (h' : LocalReturn F a b k) :
    k=o ∧ a=e ∧ (Test F e f o ↔ Test F a b k) := by
  obtain ⟨ko,ae⟩ := ((local_iff F).mp h).source.chart_marks ((local_iff F).mp h').source
  cases ae
  exact ⟨ko,rfl,⟨fun v => ⟨h',v.2⟩,fun v => ⟨h,v.2⟩⟩⟩

theorem matching_phase (d : DualTests Q e f o) (m : Matching Q e f) : PhaseTests Q e f o := by
  obtain ⟨_,v,_,rv,_,ve⟩ := d.1.geometry.anchor
  obtain ⟨_,⟨i,gi,_⟩,_⟩ := m.2 v e rv (.inl rfl) ve
  exact phase_tests_iff.mpr ⟨d,i,gi⟩

theorem select_direct (F : X → X → X) (h : Test F e f o) :
    let K := Entries F
    let P := Links K
    let r := (local_iff F).mp h.1
    let p := r.source.diagonal.tests.1.geometry.spine
    let G := flag_function F r
    WholeComparison K ∧ IntrinsicChart K e f o ∧ PointLogic K ∧ Agree K (HeightTable K) ∧
    CentreRoots K ∧ (∃ i, Generator P e i) ∧
    (∀ x y, (G x y).point = F x.point y.point ∧ (G x y).partner = F y.point x.point) ∧
    WholeComparison (Entries G) ∧ ClosedTable (Entries G) ∧
    (∃ j, Basis.Full (FlagPlane P e f) (east p) (north p) j ∧
      RealizesKernel (FlagPlane P e f) (east p) (north p) j (Entries G)) ∧
    ∀ n, ClosedTable (Entries (tower (start F h.1) (n+1)).2.val.1) := by
  intro K P r p G
  obtain ⟨s,v,_,m⟩ := (criterion F).mp h
  have phase := matching_phase s.diagonal.tests m
  obtain ⟨_,G',_,_,eq,whole,_,_,j,full,real⟩ := select_marks F s v m
  refine ⟨whole,s.intrinsic_chart,s.point_logic,s.height_iff.mpr r,
    (centre_roots_iff s).mpr phase,(phase_tests_iff.mp phase).2,fun _ _ => ⟨rfl,rfl⟩,
    advance_whole (advance (start F h.1)),(lift_closed F r).mpr m,
    ⟨j,full,real.1,?_⟩,(every_iff (start F h.1)).mpr m⟩
  exact fun x y z => (flag_entries F r x y z).symm.trans
    ((eq x y z).trans (real.2 x y z))

#print axioms Test
#print axioms criterion
#print axioms change_frame
#print axioms matching_phase
#print axioms select_direct
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
