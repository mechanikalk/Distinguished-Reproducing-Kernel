import SurvivalMotion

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

namespace Survival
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


/- No motion or witness is fixed in advance. The hypothesis applied to
   each response is expressed entirely on that response. -/
theorem criterion (F : X → X → X) :
    (LocalReturn F e f o ∧ (∃ t, Copies F e o t) ∧
      ∀ U, RankTest.Readout F e o U → Coupled (Redo (Entries F) e U)) ↔
      RealAxis.FiniteTest F e f o := by
  constructor
  · rintro ⟨l,⟨t,cp⟩,h⟩
    have r := (ReflectionTest.local_iff F).mp l
    exact ⟨l,⟨t,cp⟩,(RealAxis.finite_iff_stationary F r cp).mpr
      ((RealAxis.stationary_iff_extends F r cp).mpr ((ExtensionTest.extends_iff F r).mpr
        (fun U u => forces_meeting r (h U u))))⟩
  rintro ⟨l,⟨t,cp⟩,finite⟩
  have r := (ReflectionTest.local_iff F).mp l
  have ext := (RealAxis.stationary_iff_extends F r cp).mp
    ((RealAxis.finite_iff_stationary F r cp).mp finite)
  refine ⟨l,⟨t,cp⟩,fun U u => ?_⟩
  have hit := (ExtensionTest.extends_iff F r).mp ext U u
  exact (coupled_iff F r cp u).mpr ((full_iff F r cp u).mpr ((distinct_iff F r u).mpr hit))

/- The pointwise symmetry condition forces a single witness shared
   across all the surviving tables, with the same input and label. -/
theorem uniform (F : X → X → X) (l : LocalReturn F e f o)
    (cp : ∃ t, Copies F e o t)
    (h : ∀ U, RankTest.Readout F e o U → Coupled (Redo (Entries F) e U)) :
    let K := Entries F
    ∃ M N x u y z, LinkedPair K M N ∧ M x u ∧ K x y z ∧ ¬ K u y z ∧
      ∀ U, RankTest.Readout F e o U →
        LinkedPair (Redo K e U) M N ∧ Redo K e U x y z ∧ ¬ Redo K e U u y z := by
  intro K
  obtain ⟨_,c⟩ := cp
  have r := (ReflectionTest.local_iff F).mp l
  obtain ⟨M,N,g,x,u,y,z,m,v,no⟩ := coupled F r (K:=K) (fun _ _ _ => Iff.rfl)
  refine ⟨M,N,x,u,y,z,g,m,v,no,?_⟩
  intro U read
  have eq := (coupled_iff F r c read).mp (h U read)
  exact ⟨move_pair eq g,(eq _ _ _).mp v,fun w => no ((eq _ _ _).mpr w)⟩

open RealAxis

theorem select_survival (F : X → X → X) (l : LocalReturn F e f o)
    (cp : ∃ t, Copies F e o t)
    (h : ∀ U, RankTest.Readout F e o U → Coupled (Redo (Entries F) e U)) :
    let K := Entries F
    let P := Links K
    let r := (ReflectionTest.local_iff F).mp l
    let p := r.source.diagonal.tests.1.geometry.spine
    let G := flag_function F r
    (∀ U, Printed P e e U → (RealAxis.Compatible P e U ↔
      ∃ z, SymmetryTest.Fixed K z ∧ End P e U z ∧
        ∀ y, (Radial P e y ∧ RealAxis.Compatible P e (fun j x => U j x ∨ x=y)) ↔ y=z)) ∧
    (∀ x, SymmetryTest.Fixed K x ↔ RealAxis.Named P e x ∨
      (Radial P e x ∧ ∃ y, P x y ∧ RealAxis.Named P e y)) ∧
    (∀ U, RankTest.Readout F e o U →
      Agree K (Redo K e U) ∧ ∃ c M N, (c=o ∨ c=e) ∧ (∀ k, Mark P e k → Pass K e U c k M N) ∧
        ∀ x y z, K x y z ↔ ∃ a b, M x a ∧ N y b ∧ K a b z) ∧
    WholeComparison K ∧ IntrinsicChart K e f o ∧ PointLogic K ∧ Agree K (HeightTable K) ∧
    CentreRoots K ∧ (∃ i j, i≠j ∧ PlaneAt P e f o i e ∧ PlaneAt P e f o j e ∧
      ∀ x y, F (F x y) (F y x)=o ↔ F x y=i ∨ F x y=j) ∧
    WholeComparison (Entries G) ∧ Flow.ClosedTable (Entries G) ∧
    (∃ j, Basis.Full (FlagPlane P e f) (east p) (north p) j ∧
      RealizesKernel (FlagPlane P e f) (east p) (north p) j (Entries G)) := by
  intro K P r p G
  obtain ⟨a,b,c,d,u,v,w,roots,i,j,k,plane,_⟩ :=
    RealAxis.select_finite F ((Survival.criterion F).mp ⟨l,cp,h⟩)
  exact ⟨a,b,c,d,u,v,w,roots,i,j,k,plane⟩

theorem existence :
    (∃ (X : Type) (F : X → X → X) (e f o : X), LocalReturn F e f o ∧
      (∃ t, Copies F e o t) ∧ ∀ U, RankTest.Readout F e o U → Coupled (Redo (Entries F) e U)) ↔
    ∃ (Y : Type) (G : Y → Y → Y), ClosedTable (Entries G) ∧ WholeComparison (Entries G) := by
  apply Iff.trans _ RealAxis.finite_existence
  exact exists_congr fun _ => exists_congr fun F => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => Survival.criterion F

#print axioms criterion
#print axioms uniform
#print axioms select_survival
#print axioms existence

end Survival
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
