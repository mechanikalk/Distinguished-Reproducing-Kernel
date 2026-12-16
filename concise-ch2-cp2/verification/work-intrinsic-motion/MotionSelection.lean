import MotionLaw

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

namespace MotionTest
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


def Test (F : X → X → X) (e f o : X) :=
  LocalReturn F e f o ∧ Reproduces (Entries F) e o

theorem criterion (F : X → X → X) : Test F e f o ↔ ReflectionTest.Test F e f o :=
  ⟨fun h => ⟨h.1,(reproduction_iff ((ReflectionTest.local_iff F).mp h.1)).mp h.2⟩,
   fun h => ⟨h.1,(reproduction_iff ((ReflectionTest.local_iff F).mp h.1)).mpr h.2⟩⟩

theorem motion_wlpo (F : X → X → X) (s : Test F e f o) (v : Nat → Bool) :
    (∀ n, v n=false) ∨ ¬ (∀ n, v n=false) :=
  Marks.marks_wlpo ((ReflectionTest.criterion F).mp ((criterion F).mp s)) v

theorem motion_laws (r : ReturnsAt K e f o) (s : Reproduces K e o) :
    let P := Links K
    CentreRoots K ∧ GermInvariant K e o ∧ Invariant K e ∧
      (∀ x y, Radial P e x → Radial P e y → x≠y →
        ∃ z, Radial P e z ∧ Seen P e z ∧ ((P z x ∧ ¬ P z y) ∨ (P z y ∧ ¬ P z x))) ∧
      ∀ U, Trace P e U → Rebase K e o U ∧ Compatible K e U ∧
        ∃ c, Radial P e c ∧ ¬ Returns K e U c ∧
          (∀ b, Radial P e b → ¬ Returns K e U b → b=c) ∧
          (∀ z, Intersects P e U z ↔ Projective.plus P e c z o) ∧
          ∀ x y, ¬ Origin P x → ¬ Left K e U c x y ∧ ¬ Right K e U c x y := by
  intro P
  have d := r.source.diagonal.tests
  have bal := (reproduction_iff r).mp s
  have m := (ReflectionTest.balance_iff d).mp bal
  obtain ⟨range,all⟩ := full_range r s
  refine ⟨(centre_roots_iff r.source).mpr (matching_phase d m),
    (germ_iff r).mpr ((Marks.matching_iff d).mp m).2.2,((range_iff r).mp range).2,
    (seen_separates d).mp ((seen_iff d).mpr bal.2),?_⟩
  intro U tr
  have run := (trace_iff d).mp tr
  have reg := s.1 U tr
  exact ⟨all U tr,(compatible_iff r run).mpr (fun _ _ => regular_unique r run reg),
    lost_chart r run reg⟩

theorem select_motion (F : X → X → X) (s : Test F e f o) :
    let K := Entries F
    let P := Links K
    let r := (ReflectionTest.local_iff F).mp s.1
    let p := r.source.diagonal.tests.1.geometry.spine
    let G := flag_function F r
    WholeComparison K ∧ IntrinsicChart K e f o ∧ PointLogic K ∧ Agree K (HeightTable K) ∧
    CentreRoots K ∧ GermInvariant K e o ∧ Invariant K e ∧ RangeLaw K e o ∧
    (∀ x y, (G x y).point = F x.point y.point ∧ (G x y).partner = F y.point x.point) ∧
    WholeComparison (Entries G) ∧ ClosedTable (Entries G) ∧
    (∃ j, Basis.Full (FlagPlane P e f) (east p) (north p) j ∧
      RealizesKernel (FlagPlane P e f) (east p) (north p) j (Entries G)) ∧
    ∀ n, ClosedTable (Entries (tower (ReflectionTest.start F s.1) (n+1)).2.val.1) := by
  intro K P r p G
  obtain ⟨whole,chart,logic,height,_,_,rest⟩ := select_direct F ((criterion F).mp s)
  obtain ⟨roots,germ,inv,_⟩ := motion_laws r s.2
  exact ⟨whole,chart,logic,height,roots,germ,inv,(full_range r s.2).1,rest⟩

#print axioms Test
#print axioms criterion
#print axioms motion_wlpo
#print axioms motion_laws
#print axioms select_motion
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
