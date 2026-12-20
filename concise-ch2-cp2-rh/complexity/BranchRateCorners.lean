import BranchRateTwo

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- A candidate check depends on one parent. Two tests on
    each side of a proposed parent therefore suffice to certify that
    the same candidate works everywhere on that side. -/
theorem branch_rate_corners (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let localAt := fun d R (B : (((X → X → Prop) → Prop) → Prop)) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → (B F ↔ B G)
    let singleAt := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      ∀ U, level m S U → ∃ A, level d R A ∧ localAt d R (fun F => V F U) A
    let upAt := fun d R m S
        (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A U =>
      level m S U ∧ ∀ F, binary d R F → F A → V F U
    let downAt := fun d R m S
        (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A U =>
      level m S U ∧ ∀ F, binary d R F → ¬ F A → V F U
    ∀ d R m S V, singleAt d R m S V → ∀ A, level d R A → ∀ U, level m S U →
      (upAt d R m S V A U ↔ V (fun _ => Q e e) U ∧ V (equal A) U) ∧
      (downAt d R m S V A U ↔ V (fun _ => ¬ Q e e) U ∧ V (fun B => ¬ equal A B) U) := by
  intro equal move stage level stable binary localAt singleAt upAt downAt
  intro d R m S V one A a U u
  obtain ⟨B,b,atB⟩ := one U u
  have on : binary d R (fun _ => Q e e) :=
    ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inl ee⟩
  have off := branch_negate Q e o d R _ on
  have tag := branch_table_test w ee d R A a
  have opp := branch_negate Q e o d R _ tag
  have self : equal A A := fun _ _ => Iff.rfl
  constructor
  · refine ⟨fun p => ⟨p.2 _ on ee,p.2 _ tag self⟩,?_⟩
    rintro ⟨all,only⟩
    refine ⟨u,?_⟩
    intro F f y
    rcases f.2 B b with pos|neg
    · exact (atB _ F on f ⟨fun _ => pos,fun _ => ee⟩).mp all
    have ne : ¬ equal A B := fun eq => neg ((f.1 A B eq).mp y)
    exact (atB _ F tag f ⟨fun eq => (ne eq).elim,fun p => (neg p).elim⟩).mp only
  refine ⟨fun p => ⟨p.2 _ off (fun no => no ee),p.2 _ opp (fun ne => ne self)⟩,?_⟩
  rintro ⟨none,other⟩
  refine ⟨u,?_⟩
  intro F f no
  rcases f.2 B b with pos|neg
  · have ne : ¬ equal A B := fun eq => no ((f.1 A B eq).mpr pos)
    exact (atB _ F opp f ⟨fun _ => pos,fun _ => ne⟩).mp other
  exact (atB _ F off f ⟨fun p => (p ee).elim,fun p => (neg p).elim⟩).mp none

#print axioms branch_rate_corners
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
