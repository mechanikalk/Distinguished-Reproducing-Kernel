import FiniteRecovery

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

def FiniteTest (F : X → X → X) (e f o : X) :=
  LocalReturn F e f o ∧ (∃ t, Copies F e o t) ∧ FiniteCentres (Links (Entries F)) e

/- Every compatible list now passes every cutoff. Even the finite
   centres were only given in the antecedent of the exchange rule. -/
theorem centres_iff (F : X → X → X) (s : FiniteTest F e f o)
    (pr : Printed (Links (Entries F)) e e U) :
    let P := Links (Entries F)
    RealAxis.Compatible P e U ↔ ∀ j, Mark P e j → ∃ z, Through P e U j z := by
  intro P
  have t := (finite_criterion F).mp s
  have r := (ReflectionTest.local_iff F).mp s.1
  constructor
  · intro good j _
    obtain ⟨z,rz,all⟩ := t.2.2 U pr good
    refine ⟨z,rz,?_⟩
    intro k l mk ml x y a b ux uy
    exact all k l mk ml x y a b (ux.imp_right And.left) (uy.imp_right And.left)
  intro each j k mj mk x y a b ux uy
  obtain ⟨_,_,c⟩ := each o (.zero r.spine.origin)
  exact c j k mj mk x y a b (.inl ux) (.inl uy)

theorem select_finite (F : X → X → X) (s : FiniteTest F e f o) :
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
    ∀ (Y : Type) (J : Y → Y → Y) (l m n : Y), FiniteTest J l m n →
      (∃ C, Between F J C) ∧ ∀ x, SymmetryTest.Fixed K x ↔
        ∃ y, SymmetryTest.Fixed (Entries J) y ∧
          ∀ D, Between F J D → (∀ z, D x z ↔ y=z) ∧ (∀ z, D z y ↔ x=z) := by
  intro K P r p G
  obtain ⟨a,b,c,d,u,v,w,h,i,j,k,plane,joint⟩ := select_axis F ((finite_criterion F).mp s)
  exact ⟨a,b,c,d,u,v,w,h,i,j,k,plane,fun Y J l m n q =>
    joint Y J l m n ((finite_criterion J).mp q)⟩

theorem finite_existence :
    (∃ (X : Type) (F : X → X → X) (e f o : X), FiniteTest F e f o) ↔
    ∃ (Y : Type) (G : Y → Y → Y), ClosedTable (Entries G) ∧ WholeComparison (Entries G) := by
  apply Iff.trans _ RealAxis.existence
  exact exists_congr fun _ => exists_congr fun F => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => finite_criterion F

#print axioms FiniteTest
#print axioms centres_iff
#print axioms select_finite
#print axioms finite_existence
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
