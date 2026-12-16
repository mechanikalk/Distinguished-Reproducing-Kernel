import OrbitInverse
import OrbitUnique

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

namespace OrbitTest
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


theorem symmetries (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (two : TwoRows F e o) :
    let K := Entries F
    let P := Links K
    (∀ D, Corresponds D K K ↔ Covers D ∧
      ∃ b bit, UnitFactor P e f b ∧ ∀ x y, D x y → Acts P e f b bit x y) ∧
    (∀ D, Covers D → ∀ b c (i j : Bool), UnitFactor P e f b → UnitFactor P e f c →
      (∀ x y, D x y → Acts P e f b i x y) → (∀ x y, D x y → Acts P e f c j x y) →
      b=c ∧ i=j) ∧
    (∀ b i, UnitFactor P e f b → Corresponds (Acts P e f b i) K K ∧
      OrderBit K (Acts P e f b i) i) ∧
    (∀ b c i j, UnitFactor P e f b → UnitFactor P e f c →
      ∃ u v, (if j then Adjoint P e f b u else b=u) ∧ Times P e f u c v ∧
        UnitFactor P e f v ∧ ∀ x y,
          Chain (Acts P e f b i) (Acts P e f c j) x y ↔ Acts P e f v (Bool.xor i j) x y) ∧
    (∀ x y, Acts P e f e false x y ↔ SameRow P x y) ∧
    (∀ b, UnitFactor P e f b →
      ∃ c, Adjoint P e f b c ∧ UnitFactor P e f c ∧
        (∀ x y, Chain (Acts P e f b false) (Acts P e f c false) x y ↔ SameRow P x y) ∧
        (∀ x y, Chain (Acts P e f c false) (Acts P e f b false) x y ↔ SameRow P x y)) ∧
    (∀ b, UnitFactor P e f b → ∀ x y,
      Chain (Acts P e f b true) (Acts P e f b true) x y ↔ SameRow P x y) ∧
    ∀ b, UnitFactor P e f b → ∀ x y,
      Acts P e f b false x y ↔ Chain (Acts P e f e true) (Acts P e f b true) x y := by
  have rows := two_cover F r two
  exact ⟨fun _ => action_iff F r rows,fun _ d _ _ _ _ => action_unique F r rows d,
    fun _ i h => action r h i,fun _ _ i j u v => compose_actions r u v i j,
    acts_identity r.spine,fun _ => rotation_inverse r,fun _ => reflection_square r,
    fun _ => rotation_reflections r⟩

theorem select_orbits (F : X → X → X) (s : Test F e f o) :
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
    (∀ D, Corresponds D K K ↔ Covers D ∧
      ∃ b bit, UnitFactor P e f b ∧ ∀ x y, D x y → Acts P e f b bit x y) ∧
    (∀ U, (U=K o ∨ RankTest.Readout F e o U) → ∀ M N, LinkedPair K M N →
      ∃ y, Image P e U M y ∧ ∀ z, Image P e U M z → y=z) ∧
    ∀ (Y : Type) (J : Y → Y → Y) (l m n : Y), Test J l m n →
      let Q := Links (Entries J)
      (∃ C, Between F J C) ∧
      (∀ C D, Between F J C → Between F J D →
        ∃ u i, UnitFactor Q l m u ∧ (∀ x y z, C x y → D x z → Acts Q l m u i y z) ∧
        ∀ v j, UnitFactor Q l m v →
          (∀ x y z, C x y → D x z → Acts Q l m v j y z) → u=v ∧ i=j) ∧
      (∀ C, Between F J C → ∀ u i, UnitFactor Q l m u →
        Between F J (fun x y => ∃ z, C x z ∧ Acts Q l m u i z y)) ∧
      ∀ x, SymmetryTest.Fixed K x ↔ ∃ y, SymmetryTest.Fixed (Entries J) y ∧
        ∀ D, Between F J D → (∀ z, D x z ↔ y=z) ∧ (∀ z, D z y ↔ x=z) := by
  intro K P r p G
  have two := lift_two F r s.2
  obtain ⟨whole,chart,logic,height,roots,germ,inv,law,ph,sq,pair,wg,cg,full,step,_⟩ :=
    select_symmetry F ((criterion F).mp s)
  refine ⟨whole,chart,logic,height,roots,germ,inv,law,ph,sq,pair,wg,cg,full,step,
    (symmetries F r two).1,?_,fun _ _ _ _ _ => all_comparisons s⟩
  intro U t M N g
  obtain ⟨y,h⟩ := (s.2 U t M N g).1
  exact ⟨y,h,fun _ => output_unique F r (two_cover F r two) t g h⟩

#print axioms symmetries
#print axioms select_orbits
end OrbitTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
