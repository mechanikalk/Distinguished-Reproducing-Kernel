import ReturnOrbit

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

/- The continuation may have a different mark and a different trace.
   The same table then returns with every original mark and trace. -/
theorem recovers (s : Restart F e f o) :
    let K := Entries F
    (∃ t, Copies F e o t) ∧
    ∀ U, MotionTest.Trace (Links K) e U → Agree K (Redo K e U) := by
  intro K
  have r := (ReflectionTest.local_iff F).mp s.1
  obtain ⟨t,cp⟩ := (copy_by_orbit r).mpr s.2.1
  exact ⟨⟨t,cp⟩, fun U h => (next_iff F r cp ((readout_iff F r).mpr h)).mp (s.2.2 U h)⟩

theorem reuse_test (F : X → X → X) :
    let K := Entries F
    Restart F e f o ↔ LocalReturn F e f o ∧
    (∀ M N v, LinkedPair K M N → M e v →
      ∃ U, MotionTest.Trace (Links K) e U ∧ (∃ a, Left K e U o e a) ∧
        ∀ b, Left K e U o e b → b=v ∨ Links K v b) ∧
    ∀ U, MotionTest.Trace (Links K) e U →
      let S := Redo K e U
      ∃ x y z a b, S x y z ∧ (S z a b ∨ S a z b) := by
  intro K
  constructor
  · intro s
    obtain ⟨⟨_,cp⟩,all⟩ := recovers s
    have r := (ReflectionTest.local_iff F).mp s.1
    exact ⟨s.1,s.2.1,fun U h => (reuse_iff F r cp ((readout_iff F r).mpr h)).mpr (all U h)⟩
  rintro ⟨l,orb,again⟩
  have r := (ReflectionTest.local_iff F).mp l
  obtain ⟨_,cp⟩ := (copy_by_orbit r).mpr orb
  refine ⟨l,orb,fun U tr => ?_⟩
  have read := (readout_iff F r).mpr tr
  exact (next_iff F r cp read).mpr ((reuse_iff F r cp read).mp (again U tr))

theorem criterion (F : X → X → X) :
    Restart F e f o ↔ RealAxis.FiniteTest F e f o := by
  apply Iff.trans _ (Survival.criterion F)
  constructor
  · intro s
    have r := (ReflectionTest.local_iff F).mp s.1
    obtain ⟨⟨t,cp⟩,all⟩ := recovers s
    exact ⟨s.1,⟨t,cp⟩, fun U read => (Survival.coupled_iff F r cp read).mpr
      (all U ((readout_iff F r).mp read))⟩
  rintro ⟨l,⟨_,cp⟩,all⟩
  have r := (ReflectionTest.local_iff F).mp l
  refine ⟨l,orbit_report r cp,fun U tr => ?_⟩
  have read := (readout_iff F r).mpr tr
  exact (next_iff F r cp read).mpr ((Survival.coupled_iff F r cp read).mp (all U read))

open RealAxis

theorem select_restart (F : X → X → X) (s : Restart F e f o) :
    let K := Entries F
    let P := Links K
    let r := (ReflectionTest.local_iff F).mp s.1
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
      RealizesKernel (FlagPlane P e f) (east p) (north p) j (Entries G)) ∧
    ∀ (Y : Type) (J : Y → Y → Y) (l m n : Y), Restart J l m n →
      (∃ C, Between F J C) ∧ ∀ x, SymmetryTest.Fixed K x ↔
        ∃ y, SymmetryTest.Fixed (Entries J) y ∧
          ∀ D, Between F J D → (∀ z, D x z ↔ y=z) ∧ (∀ z, D z y ↔ x=z) := by
  intro K P r p G
  obtain ⟨a,b,c,d,u,v,w,h,i,j,k,plane,joint⟩ := RealAxis.select_finite F ((SymReturn.criterion F).mp s)
  exact ⟨a,b,c,d,u,v,w,h,i,j,k,plane,fun Y J l m n q =>
    joint Y J l m n ((SymReturn.criterion J).mp q)⟩

theorem existence :
    (∃ (X : Type) (F : X → X → X) (e f o : X), Restart F e f o) ↔
    ∃ (Y : Type) (G : Y → Y → Y), ClosedTable (Entries G) ∧ WholeComparison (Entries G) := by
  apply Iff.trans _ RealAxis.finite_existence
  exact exists_congr fun _ => exists_congr fun F => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => SymReturn.criterion F

#print axioms recovers
#print axioms reuse_test
#print axioms criterion
#print axioms select_restart
#print axioms existence

end SymReturn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
