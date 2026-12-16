import AxisFixed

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
variable {B : X → X → X} {k s d : X}

namespace RealAxis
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

/- This part needs only a particular constant completion. It does
   not use Stationary, even for lists other than U. -/
theorem unique_centre (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : Copies F e o t) (pr : Printed (Links (Entries F)) e e U)
    (rz : Radial (Links (Entries F)) e z)
    (all : RealAxis.Compatible (Links (Entries F)) e (fun j x => U j x ∨ x=z)) :
    let P := Links (Entries F)
    SymmetryTest.Fixed (Entries F) z ∧ End P e U z ∧
    ∀ y, (Radial P e y ∧ RealAxis.Compatible P e (fun j x => U j x ∨ x=y)) ↔ y=z := by
  intro P
  have d := r.source.diagonal.tests
  obtain ⟨fixed,lim,one⟩ := pinned F r h pr rz ((constant_iff d rz).mp all).2
  refine ⟨fixed,lim,fun y => ⟨?_,?_⟩⟩
  · exact fun ⟨ry,a⟩ => one y ry ((constant_iff d ry).mp a).2
  rintro rfl
  exact ⟨rz,all⟩

theorem select_axis (F : X → X → X) (s : RealAxis.Test F e f o) :
    let K := Entries F
    let P := Links K
    let r := (ReflectionTest.local_iff F).mp s.1
    let p := r.source.diagonal.tests.1.geometry.spine
    let G := flag_function F r
    (∀ U, Printed P e e U → (RealAxis.Compatible P e U ↔
      ∃ z, SymmetryTest.Fixed K z ∧ End P e U z ∧
        ∀ y, (Radial P e y ∧ RealAxis.Compatible P e (fun j x => U j x ∨ x=y)) ↔ y=z)) ∧
    (∀ x, SymmetryTest.Fixed K x ↔ Named P e x ∨
      (Radial P e x ∧ ∃ y, P x y ∧ Named P e y)) ∧
    (∀ U, RankTest.Readout F e o U →
      Agree K (Redo K e U) ∧ ∃ c M N, (c=o ∨ c=e) ∧ (∀ k, Mark P e k → Pass K e U c k M N) ∧
        ∀ x y z, K x y z ↔ ∃ a b, M x a ∧ N y b ∧ K a b z) ∧
    WholeComparison K ∧ IntrinsicChart K e f o ∧ PointLogic K ∧ Agree K (HeightTable K) ∧
    CentreRoots K ∧ (∃ i j, i≠j ∧ PlaneAt P e f o i e ∧ PlaneAt P e f o j e ∧
      ∀ x y, F (F x y) (F y x)=o ↔ F x y=i ∨ F x y=j) ∧
    WholeComparison (Entries G) ∧ Flow.ClosedTable (Entries G) ∧
    (∃ j, Basis.Full (FlagPlane P e f) (east p) (north p) j ∧
      RealizesKernel (FlagPlane P e f) (east p) (north p) j (Entries G)) ∧
    ∀ (Y : Type) (J : Y → Y → Y) (l m n : Y), RealAxis.Test J l m n →
      (∃ C, Between F J C) ∧ ∀ x, SymmetryTest.Fixed K x ↔
        ∃ y, SymmetryTest.Fixed (Entries J) y ∧
          ∀ D, Between F J D → (∀ z, D x z ↔ y=z) ∧ (∀ z, D z y ↔ x=z) := by
  intro K P r p G
  obtain ⟨t,h⟩ := s.2.1
  obtain ⟨⟨_,_,_,_,_,_,_,motion⟩,whole,chart,logic,ht,roots,_,_,_,
    ⟨i,j,ne,_,_,left,right,_,loop⟩,_,_,wg,cg,full,_,_,_,other⟩ :=
      ExtensionTest.select_extension F ((RealAxis.criterion F).mp s)
  refine ⟨?_,fixed_iff_names F r h,?_,whole,chart,logic,ht,roots,
    ⟨i,j,ne,left,right,loop⟩,wg,cg,full,?_⟩
  · intro U pr
    constructor
    · intro good
      obtain ⟨z,rz,hz⟩ := s.2.2 U pr good
      exact ⟨_,unique_centre F r h pr rz hz⟩
    rintro ⟨z,_,_,only⟩
    obtain ⟨rz,v⟩ := (only z).mpr rfl
    exact ((constant_iff r.source.diagonal.tests rz).mp v).1
  · intro U read
    exact ⟨(motion U read).1,(motion U read).2.2.1⟩
  intro Y J l m n test
  obtain ⟨someC,_,_,one⟩ := other Y J l m n ((RealAxis.criterion J).mp test)
  exact ⟨someC,one⟩

#print axioms unique_centre
#print axioms select_axis
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
