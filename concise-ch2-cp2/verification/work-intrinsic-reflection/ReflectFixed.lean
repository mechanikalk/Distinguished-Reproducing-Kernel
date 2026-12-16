import ReflectAction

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


variable {g : X → X}

/- No representative is chosen. Over x the unique fixed flag is (x,g x).
   Projection and pairing are two-sided inverses on the fixed subtype,
   and restriction of the new table there gives the old operation. -/
theorem restore (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (t : ∀ x, Twin (Links (Entries F)) e f x (g x)) (inv : ∀ x, g (g x)=x) :
    let p := r.source.diagonal.tests.1.geometry.spine
    let G := flag_function F r
    let Y := {u : Flag (Links (Entries F)) e f // reflect p t u=u}
    let π := fun y : Y => y.val.point
    ∃ s : X → Y, (∀ x, π (s x)=x) ∧ (∀ y, s (π y)=y) ∧
      (∀ x y, G (s x).val (s y).val=(s (F x y)).val) ∧
      (∀ x y, G x y = (s (F x.point y.point)).val) ∧
      ∀ u v w : Y, G u.val v.val=w.val ↔ F (π u) (π v)=π w := by
  intro p G Y π
  let s : X → Y := fun x => ⟨pairWith t x,(fixed_iff p t inv _).mpr rfl⟩
  have every (u v : Flag (Links (Entries F)) e f) : G u v=(s (F u.point v.point)).val :=
    (flag_entries F r u v _).mp rfl
  refine ⟨s,fun _ => rfl,?_,fun x y => every (s x).val (s y).val,every,
    fun u v w => (flag_entries F r u.val v.val w.val).symm⟩
  intro y
  apply Subtype.ext
  exact (fixed_iff p t inv y.val).mp y.property

theorem canonical_fixed (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    let p := r.source.diagonal.tests.1.geometry.spine
    let G := flag_function F r
    let P := Links (Entries G)
    let r' := lift_return F r
    let p' := r'.source.diagonal.tests.1.geometry.spine
    let H := flag_function G r'
    let t := next_twin F r
    let a := reflect p' t
    let s := pairWith t
    (∀ u, a (a u)=u) ∧
    (∀ u, a u=u ↔ s u.point=u) ∧
    (∀ x, ∃ u : Flag P (east p) (north p), u.point=x ∧ a u=u ∧ ∀ v : Flag P (east p) (north p), v.point=x → a v=v → v=u) ∧
    (∀ u v, H (a u) v=H u v ∧ H u (a v)=H u v ∧ a (H u v)=H u v) ∧
    (∀ u v, H u v=s (G u.point v.point)) ∧
    (∀ b u v w, Dual (FlagPlane P (east p) (north p)) (east p') b (a u) (a v) w ↔
      Dual (FlagPlane P (east p) (north p)) (east p') b u v w) ∧
    (∀ u, ¬ a u≠u) ∧
    ((∀ u, a u=u) ↔ StableEquality X) ∧ (Rigid H ↔ StableEquality X) := by
  intro p G P r' p' H t a s
  have inv := turn_twice p
  have keep := exact_action G r' t
  refine ⟨reflect_twice p' t inv,fixed_iff p' t inv,fixes_one p' t inv,
    fun u v => ⟨keep.1 u v,keep.2.1 u v,keep.2.2.1 u v⟩,
    fun u v => (flag_entries G r' u v _).mp rfl,signed_labels p' t,?_,
    (fixes_all_iff p' t inv).trans (stable_flag p),
    (rigid_iff G r' t inv).trans (stable_flag p)⟩
  intro u
  exact (equality_on_rows H (lift_return G r') _ _).mp (keep.1 u)

theorem exact_copy (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    let p := r.source.diagonal.tests.1.geometry.spine
    let G := flag_function F r
    let P := Links (Entries G)
    let r' := lift_return F r
    let H := flag_function G r'
    let a := reflect r'.source.diagonal.tests.1.geometry.spine (next_twin F r)
    let Y := {u : Flag P (east p) (north p) // a u=u}
    let π := fun y : Y => y.val.point
    ∃ s : Flag (Links (Entries F)) e f → Y, (∀ x, π (s x)=x) ∧ (∀ y, s (π y)=y) ∧
      (∀ x y, H (s x).val (s y).val=(s (G x y)).val) ∧
      (∀ x y, H x y = (s (G x.point y.point)).val) ∧
      ∀ u v w : Y, H u.val v.val=w.val ↔ G (π u) (π v)=π w :=
  restore _ (lift_return F r) (next_twin F r) (turn_twice _)

#print axioms restore
#print axioms canonical_fixed
#print axioms exact_copy
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
