import ReflectSelection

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


/- Full coverage on both sides and preservation of the table already
   transport the incidence, even if the relation is multivalued. -/
theorem compare_edges (F : X → X → X) (G : Y → Y → Y) (D : X → Y → Prop)
    (left : ∀ x, ∃ u, D x u) (right : ∀ u, ∃ x, D x u)
    (keep : ∀ x y z u v w, D x u → D y v → D z w → (F x y=z ↔ G u v=w)) :
    Bridge (Links (Entries F)) (Links (Entries G)) D := by
  have edges {x y u v} (h : D x u) (k : D y v) :
      KernelEdges (Entries F) x y ↔ KernelEdges (Entries G) u v := by
    constructor
    · rintro ⟨z,w,f,c⟩
      obtain ⟨a,ha⟩ := left z
      obtain ⟨b,hb⟩ := left w
      refine ⟨a,b,(keep _ _ _ _ _ _ h k ha).mp f,?_⟩
      intro t
      obtain ⟨s,st⟩ := right t
      exact (keep _ _ _ _ _ _ ha st hb).mp (c s)
    rintro ⟨z,w,g,c⟩
    obtain ⟨a,ha⟩ := right z
    obtain ⟨b,hb⟩ := right w
    refine ⟨a,b,(keep _ _ _ _ _ _ h k ha).mpr g,?_⟩
    intro t
    obtain ⟨s,ts⟩ := left t
    exact (keep _ _ _ _ _ _ ha ts hb).mpr (c s)
  exact ⟨left,right,fun h k => or_congr (edges h k) (edges k h)⟩

theorem stage_test (s : Stage) :
    Test s.2.val.1 s.2.val.2.1 s.2.val.2.2.1 s.2.val.2.2.2 ↔ matched s := by
  have d := ((local_iff _).mp s.2.property).source.diagonal.tests
  exact ⟨fun h => (balance_iff d).mp h.2,fun m => ⟨s.2.property,(balance_iff d).mpr m⟩⟩

theorem unique_towers (s t : Stage) (a : matched s) (b : matched t) (m n : Nat) :
    let u := tower s m
    let v := tower t n
    let F := u.2.val.1
    let G := v.2.val.1
    ∃ D : u.1 → v.1 → Prop, Bridge (Links (Entries F)) (Links (Entries G)) D ∧
      (∀ x y p q, D x p → D y q →
        (∀ z r, D z r → (F x y=z ↔ G p q=r)) ∧ D (F x y) (G p q) ∧
        (∀ z, D z (G p q) → z=F x y) ∧ ∀ r, D (F x y) r → r=G p q) ∧
      (StableEquality u.1 → ∀ x y p, D x p → D y p → x=y) ∧
      (StableEquality v.1 → ∀ x p q, D x p → D x q → p=q) := by
  intro u v F G
  have l := (criterion F).mp ((stage_test u).mpr ((at_stage s m).2.2.1.mpr a))
  have r := (criterion G).mp ((stage_test v).mpr ((at_stage t n).2.2.1.mpr b))
  obtain ⟨D,left,right,keep⟩ := unique_function (to_frame.mp l) (to_frame.mp r)
  refine ⟨D,compare_edges F G D left right (fun x y z p q w h k =>
    (keep x y p q h k).1 z w),keep,?_,?_⟩
  · intro st x y p h k
    apply st
    apply (equality_on_rows F ((local_iff F).mp u.2.property) x y).mp
    intro z
    obtain ⟨q,zq⟩ := left z
    exact (keep y z p q k zq).2.2.1 _ (keep x z p q h zq).2.1
  intro st x p q h k
  apply st
  apply (equality_on_rows G ((local_iff G).mp v.2.property) p q).mp
  intro w
  obtain ⟨y,yw⟩ := right w
  exact (keep x y q w k yw).2.2.2 _ (keep x y p w h yw).2.1

#print axioms compare_edges
#print axioms stage_test
#print axioms unique_towers
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
