import SymIntrinsic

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

namespace SymmetryTest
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


theorem select_symmetry (F : X → X → X) (s : Test F e f o) :
    let K := Entries F
    let P := Links K
    let r := (ReflectionTest.local_iff F).mp s.1
    let p := r.source.diagonal.tests.1.geometry.spine
    let G := flag_function F r
    WholeComparison K ∧ IntrinsicChart K e f o ∧ PointLogic K ∧ Agree K (HeightTable K) ∧
    CentreRoots K ∧ GermInvariant K e o ∧ MotionTest.Invariant K e ∧ RangeLaw K e o ∧
    (∃ i j, i≠j ∧ Plus P e f i j o ∧ Adjoint P e f i j ∧
      PlaneAt P e f o i e ∧ PlaneAt P e f o j e ∧
      (∀ a, (∃ x, Radial P e x ∧ F x e = a ∧ F (F x e) (F e x) = o) ↔ a=i ∨ a=j) ∧
      ∀ x y, F (F x y) (F y x) = o ↔ F x y=i ∨ F x y=j) ∧
    (∀ i w, PlaneAt P e f o i w → ∃ b, Adjoint P e f b b ∧ Times P e f b b w) ∧
    (∀ x y, (G x y).point = F x.point y.point ∧ (G x y).partner = F y.point x.point) ∧
    WholeComparison (Entries G) ∧ ClosedTable (Entries G) ∧
    (∃ j, Basis.Full (FlagPlane P e f) (east p) (north p) j ∧
      RealizesKernel (FlagPlane P e f) (east p) (north p) j (Entries G)) ∧
    (∀ n, ClosedTable (Entries (tower (ReflectionTest.start F s.1) (n+1)).2.val.1)) ∧
    (∀ x y z, LocalReturn F x y z → e=x ∧ o=z) ∧
    (∀ z, CheckedColumn F e o z) ∧
    (∀ x, Radial P e x ↔ ∀ D, Corresponds D K K → Transport K D → ∀ y, D x y → x=y) ∧
    (∀ x, Fixed K x ↔ Adjoint P e f x x) ∧
    (∀ x y, Fixed K (F x y) ↔ F x y=F y x) ∧
    (∀ x y z, (∃ D, Corresponds D K K ∧ D (F x y) z) ↔ z=F x y ∨ z=F y x) ∧
    (∀ D, Corresponds D K K ↔ D e e ∧ (Transport K D ∨ Crosses K D)) ∧
    (∀ D, Corresponds D K K → ∃ b, OrderBit K D b ∧ ∀ c, OrderBit K D c → c=b) ∧
    (∀ b, ∃ D, Corresponds D K K ∧ OrderBit K D b) ∧
    (∀ D M b c, OrderBit K D b → OrderBit K M c → OrderBit K (Chain D M) (Bool.xor b c)) ∧
    (∀ D, Corresponds D K K → ∀ x y u v, D x u → D y v → F x y ≠ F y x →
      (Transport K D ↔ F x y=F u v) ∧ (Crosses K D ↔ F x y=F v u)) ∧
    (∃ x, F x e ≠ F e x) ∧
    (∃ i j, i≠j ∧ Plus P e f i j o ∧ Adjoint P e f i j ∧ PlaneAt P e f o i e ∧
      PlaneAt P e f o j e ∧ (∀ x y, F (F x y) (F y x)=o ↔ F x y=i ∨ F x y=j) ∧
      (∀ B : X → Prop, (∀ D, Corresponds D K K → ∀ x y, D x y → (B x ↔ B y)) → (B i ↔ B j)) ∧
      (∀ a b c d, (∃ x, FourReadings P e f i x a b c d) ↔
        Fixed K a ∧ Fixed K b ∧ Fixed K c ∧ Fixed K d) ∧
      ∀ D, Corresponds D K K → D f f →
        (D i i ∨ D i j) ∧ ¬ (D i i ∧ D i j) ∧
        (D i i ↔ ∀ x y, D x y → SameRow P x y) ∧
        (D i j ↔ ∀ x y, D x y → Twin P e f x y)) ∧
    Fixed K o ∧ Fixed K e ∧ o ≠ e ∧
    (∀ x y, Fixed K x → Fixed K y →
      (∃ z, Fixed K z ∧ Plus P e f x y z) ∧
      (∃ z, Fixed K z ∧ Plus P e f y z x) ∧
      (∃ z, Fixed K z ∧ Times P e f x y z)) ∧
    ∀ x, Fixed K x → x≠o → ∃ y, Fixed K y ∧ Times P e f x y e ∧ Times P e f y x e ∧
      ∀ z, Times P e f x z e → z=y := by
  intro K P r p G
  obtain ⟨whole,chart,logic,height,roots,germ,inv,law,phases,sq,entries,wg,cg,basis,tower⟩ :=
    RankTest.select_rank F ((criterion F).mp s)
  exact ⟨whole,chart,logic,height,roots,germ,inv,law,phases,sq,entries,wg,cg,basis,tower,
    from_rows F s.1 s.2.2⟩

#print axioms select_symmetry
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
