import ExtendRebuild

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

/- The second point t is an output fixed by the table. Both legs of
   a comparison may be tested independently, including on later stages. -/
theorem select_extension (F : X → X → X) (s : ExtensionTest.Test F e f o) :
    let K := Entries F
    let P := Links K
    let r := (ReflectionTest.local_iff F).mp s.1
    let p := r.source.diagonal.tests.1.geometry.spine
    let G := flag_function F r
    (∃ t, Radial P e t ∧ F e t=o ∧ Copies F e o t ∧ (∀ v, Copies F e o v → t=v) ∧
      (∀ U, RankTest.Readout F e o U →
        let A := PairAt K e t U
        ∃ x y, (A o x y ∧ ¬ A e x y) ∨ (A e x y ∧ ¬ A o x y)) ∧
      (∀ U, RankTest.Readout F e o U → ∀ x y z,
        (∀ k, Mark P e k → PrefixRedo K e U k x y z) ↔ Redo K e U x y z) ∧
      ∀ U, RankTest.Readout F e o U →
        Agree K (Redo K e U) ∧
        (∀ k, Mark P e k → Agree K (PrefixRedo K e U k)) ∧
        (∃ c M N, (c=o ∨ c=e) ∧ (∀ k, Mark P e k → Pass K e U c k M N) ∧
          ∀ x y z, K x y z ↔ ∃ a b, M x a ∧ N y b ∧ K a b z) ∧
        (∀ x y, (Radial P e x ∧ Radial P e y ∧ F x y=o) ↔ ∃ c, PairAt K e t U c x y) ∧
        ∃ z d, Intersects P e U z ∧ Radial P e d ∧ Projective.plus P e d z o ∧
          (∀ c, Radial P e c → ((∃ x y, PairAt K e t U c x y) ↔ c≠d)) ∧
          ∀ c x y, PairAt K e t U c x y ↔ Projective.plus P e c z x ∧ Radial P e y ∧ F x y=o) ∧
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
    ∀ (Y : Type) (J : Y → Y → Y) (l m n : Y), ExtensionTest.Test J l m n →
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
  have a := (ExtensionTest.criterion F).mp s
  obtain ⟨whole,chart,logic,height,roots,germ,inv,law,ph,sq,pair,wg,cg,full,step,act,img,other⟩ :=
    select_orbits F a
  refine ⟨?_,whole,chart,logic,height,roots,germ,inv,law,ph,sq,pair,wg,cg,full,step,act,img,?_⟩
  · obtain ⟨t,h,g⟩ := s.2
    obtain ⟨rt,et⟩ := pair_partner r h
    exact ⟨_,rt,et,h,fun _ => pair_unique r h,(test_at_marks r h).mp g,
      (exchange_iff r h).mp g,fun _ => rebuild r h g⟩
  exact fun _ J _ _ _ b => other _ J _ _ _ ((ExtensionTest.criterion J).mp b)

#print axioms select_extension
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
