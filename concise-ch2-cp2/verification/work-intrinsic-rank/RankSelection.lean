import RankAsymmetry
import RankRecover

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

namespace RankTest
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


/- Solutions x of the same equation may differ. Their labels take
   exactly two values, and each value is realized at an axial x. -/
theorem two_labels (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : CentreRoots (Entries F)) :
    let P := Links (Entries F)
    ∃ i j, i≠j ∧ Plus P e f i j o ∧ Adjoint P e f i j ∧
      PlaneAt P e f o i e ∧ PlaneAt P e f o j e ∧
      (∀ a, (∃ x, Radial P e x ∧ F x e = a ∧ F (F x e) (F e x) = o) ↔ a=i ∨ a=j) ∧
      ∀ x y, F (F x y) (F y x) = o ↔ F x y=i ∨ F x y=j := by
  intro P
  have d := r.source.diagonal.tests
  have p := r.spine
  have anc := d.1.geometry.anchor
  have m : Abelian P e f := fun {_ _ _} t => dilation_order p anc d.2 t
  obtain ⟨_,i,g⟩ := phase_tests_iff.mp ((centre_roots_iff r.source).mp h)
  have q := generator_phase p anc m g
  obtain ⟨j,ne,s,pair⟩ := phase_pair p anc m q
  have both (a) : Generator P e a ↔ a=i ∨ a=j :=
    Iff.trans ⟨fun v => (phase_image_iff p anc).mpr (generator_phase p anc m v),
      fun v => phase_generator p anc ((phase_image_iff p anc).mp v)⟩ (pair a)
  have plane (a) (v : Generator P e a) : PlaneAt P e f o a e := by
    obtain ⟨_,_,eq,hx⟩ := (phase_labels F r a).mp v
    exact eq ▸ unit_plane F r hx
  obtain ⟨_,ij,_,neg⟩ := q
  have eq := (Seed.moves p.incidence p.moves).cancel p.origin neg s
  exact ⟨i,j,ne,s,eq ▸ ij,plane i g,plane j ((both j).mpr (.inr rfl)),
    fun a => (phase_labels F r a).symm.trans (both a),
    fun x y => (loop_iff F r x y).trans (both _)⟩

theorem select_rank (F : X → X → X) (s : Test F e f o) :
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
    ∀ n, ClosedTable (Entries (tower (ReflectionTest.start F s.1) (n+1)).2.val.1) := by
  intro K P r p G
  obtain ⟨whole,chart,logic,height,roots,germ,inv,law,rest⟩ :=
    MotionTest.select_motion F ((criterion F).mp s)
  exact ⟨whole,chart,logic,height,roots,germ,inv,law,two_labels F r roots,
    fun _ _ g => (square_iff F r g).mp ((centre_loop F r).mp roots),rest⟩

#print axioms two_labels
#print axioms select_rank
end RankTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
