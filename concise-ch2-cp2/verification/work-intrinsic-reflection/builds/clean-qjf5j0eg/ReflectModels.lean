import ReflectPlane

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open Probes (Entries)
open ReflectionTest
open NativeIncidenceDiagram (StableEquality)
namespace ReflectionExamples

/- An incidence bridge may be multivalued. Even this would transport
   the quarter turn of the extension to the ground plane. -/
theorem disjoint_towers (m n : Nat) :
    let s := tower (modelStage Extension) m
    let t := tower (modelStage Concise.FieldModel.Ground) n
    ∀ D : s.1 → t.1 → Prop, ¬ Bridge (Links (Entries s.2.val.1)) (Links (Entries t.2.val.1)) D := by
  intro s t D b
  let G := Concise.FieldModel.Ground
  obtain ⟨_,i,j,l,r,_,_,_,_,a⟩ := concrete_iso Extension m
  obtain ⟨_,u,v,l',r',_,_,_,_,a'⟩ := concrete_iso G n
  apply no_incidence_bridge (fun x y => D (i x) (u y))
  constructor
  · intro x
    obtain ⟨y,h⟩ := b.left (i x)
    exact ⟨v y,by rw [r']; exact h⟩
  · intro y
    obtain ⟨x,h⟩ := b.right (u y)
    exact ⟨j x,by rw [r]; exact h⟩
  intro x y p q h k
  have edge := (a (i x) (i y)).symm.trans ((b.edge h k).trans (a' (u p) (u q)))
  rw [l,l,l',l'] at edge
  exact ((model_frame Extension).2 x y).trans (edge.trans ((model_frame G).2 p q).symm)

theorem distinct_models :
    let s := modelStage Extension
    let t := modelStage Concise.FieldModel.Ground
    CentreRoots (Entries s.2.val.1) ∧ Readings.Periodic (Links (Entries s.2.val.1)) pe pf ∧
    (∀ n, Rigid (tower s n).2.val.1 ∧ (∃ i j, Iso s (tower s n) i j) ∧
      WholeComparison (Entries (tower s n).2.val.1) ∧ ¬ Flow.ClosedTable (Entries (tower s n).2.val.1)) ∧
    (∀ n, Rigid (tower t n).2.val.1 ∧ (∃ i j, Iso t (tower t n) i j) ∧
      WholeComparison (Entries (tower t n).2.val.1) ∧ ¬ Flow.ClosedTable (Entries (tower t n).2.val.1)) ∧
    ∀ m n (D : (tower s m).1 → (tower t n).1 → Prop),
      ¬ Bridge (Links (Entries (tower s m).2.val.1)) (Links (Entries (tower t n).2.val.1)) D := by
  intro s t
  obtain ⟨_,_,roots,_,periodic,_⟩ := Marks.mark_gap
  refine ⟨roots,periodic,?_,?_,disjoint_towers⟩
  · intro n
    obtain ⟨rigid,iso⟩ := concrete_iso Extension n
    exact ⟨rigid,iso,(at_stage s n).2.1,fun c => no_extension ((some_iff s).mp ⟨n,c⟩)⟩
  intro n
  obtain ⟨rigid,iso⟩ := concrete_iso Concise.FieldModel.Ground n
  exact ⟨rigid,iso,(at_stage t n).2.1,fun c => no_ground ((some_iff t).mp ⟨n,c⟩)⟩

theorem recorded_models : VerifiedBit constructedTable (
    let s := modelStage Extension
    let t := modelStage Concise.FieldModel.Ground
    CentreRoots (Entries s.2.val.1) ∧ Readings.Periodic (Links (Entries s.2.val.1)) pe pf ∧
    (∀ n, Rigid (tower s n).2.val.1 ∧ (∃ i j, Iso s (tower s n) i j) ∧
      WholeComparison (Entries (tower s n).2.val.1) ∧ ¬ Flow.ClosedTable (Entries (tower s n).2.val.1)) ∧
    (∀ n, Rigid (tower t n).2.val.1 ∧ (∃ i j, Iso t (tower t n) i j) ∧
      WholeComparison (Entries (tower t n).2.val.1) ∧ ¬ Flow.ClosedTable (Entries (tower t n).2.val.1)) ∧
    ∀ m n (D : (tower s m).1 → (tower t n).1 → Prop),
      ¬ Bridge (Links (Entries (tower s m).2.val.1)) (Links (Entries (tower t n).2.val.1)) D) :=
  verify_proof _ distinct_models

#print axioms disjoint_towers
#print axioms distinct_models
#print axioms recorded_models
end ReflectionExamples
end Concise.FieldModel
