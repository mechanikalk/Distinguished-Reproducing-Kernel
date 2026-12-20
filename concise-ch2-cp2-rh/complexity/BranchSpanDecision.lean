import BranchSpanCount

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

/-- Decide the bound by seeking a single subset that is both
    small enough and meets every nonempty set of answers. The two
    finite resolutions have different domains. -/
theorem branch_span_decision (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
      (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
      ∀ A, level m S A → H A ∨ ¬ H A
    let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let hitsWithin := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b =>
      ∃ T : (X → X → Prop) → Prop, (∀ A, T A → level m S A) ∧
        (∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A) ∧
        ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k T
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let resolves := fun d R => ∀ C, clear d R C →
      (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
    let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ R F, SameViews Q R → binary d R F →
        level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
        ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
    let hits := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (H : (X → X → Prop) → Prop) =>
      ∀ F, binary d R F → finds m S (V F) → ∃ A, level m S A ∧ H A ∧ V F A
    let boundedSet := fun m S (H : (X → X → Prop) → Prop) b =>
      ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k (fun A => level m S A ∧ H A)
    ∀ d R, resolves d R → ∀ m S, SameViews Q S → rc_count Q e o m →
      indexed m (level m S) → resolves m S → ∀ pick, rule m pick → ∀ V, legal d R m S V →
        ∀ b, rc_count Q e o b →
          (hitsWithin d R m S V b ↔ ∃ H, binary m S H ∧ hits d R m S V H ∧ boundedSet m S H b) ∧
          (hitsWithin d R m S V b ∨ ¬ hitsWithin d R m S V b) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds indexed
  intro hitsWithin clear resolves rule hits boundedSet
  intro d R input m S s hm idx candidates pick select V ok b hb
  have pass := branch_span_hit Q e o ee d R input m S s pick select V ok
  have size := branch_span_count w ee m S hm idx b hb
  let B := fun H => hits d R m S V H ∧ boundedSet m S H b
  have test : clear m S B := by
    constructor
    · intro H v
      rcases pass.1 H v with hit|no
      · rcases size.1 H v with small|big
        · exact .inl ⟨hit,small⟩
        exact .inr (fun pair => big pair.2)
      exact .inr (fun pair => no pair.1)
    intro H J x y same
    have p := pass.2 H J x y same
    have q := size.2 H J x y same
    exact ⟨fun pair => ⟨p.mp pair.1,q.mp pair.2⟩,fun pair => ⟨p.mpr pair.1,q.mpr pair.2⟩⟩
  have exactBound : hitsWithin d R m S V b ↔ ∃ H, binary m S H ∧ B H := by
    constructor
    · rintro ⟨T,valid,hit,k,hk,le,num⟩
      obtain ⟨v,index⟩ := branch_span_members w ee m S k hk T num valid
      refine ⟨_,v,?_,k,hk,le,index⟩
      intro F f yes
      obtain ⟨A,a,good⟩ := hit F f yes
      exact ⟨A,valid A a,⟨A,a,fun _ _ => Iff.rfl⟩,good⟩
    rintro ⟨H,_,hit,small⟩
    refine ⟨fun A => level m S A ∧ H A,fun _ u => u.1,?_,small⟩
    intro F f yes
    obtain ⟨A,a,h,good⟩ := hit F f yes
    exact ⟨A,⟨a,h⟩,good⟩
  refine ⟨exactBound,?_⟩
  rcases candidates B test with yes|no
  · exact .inl (exactBound.mpr yes)
  exact .inr (fun hit => no (exactBound.mp hit))

#print axioms branch_span_decision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
