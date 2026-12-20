import BranchSpanSubset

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

/-- Decide whether the proposed set meets every nonempty answer set
    by resolving inputs with an answer but no answer in the set. -/
theorem branch_span_hit (Q : X → X → Prop) (e o : X) (ee : Q e e) :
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
    let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ R F, SameViews Q R → binary d R F →
        level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
        ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let resolves := fun d R => ∀ C, clear d R C →
      (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
    let hits := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (H : (X → X → Prop) → Prop) =>
      ∀ F, binary d R F → finds m S (V F) → ∃ A, level m S A ∧ H A ∧ V F A
    ∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
      ∀ V, legal d R m S V → clear m S (hits d R m S V) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds rule
  intro clear resolves hits d R resolve m S s pick select V law
  have test (W : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
      (ok : legal d R m S W) : clear d R (fun F => finds m S (W F)) := by
    obtain ⟨reg,same,_⟩ := branch_fiber_restrict Q e o d R m S W
    have read := (branch_fiber_boolean Q e o ee d R m S _ (reg.mp ok) pick select s).2.2
    constructor
    · intro F f
      rcases read.1 F f with yes|no
      · exact .inl ((same F).mpr yes)
      exact .inr (fun h => no ((same F).mp h))
    intro F G f g eq
    exact (same F).trans ((read.2 F G f g eq).trans (same G).symm)
  constructor
  · intro H h
    let J := fun F A => H A ∧ V F A
    have valid : legal d R m S J := by
      constructor
      · intro F f
        constructor
        · intro A B a eq
          have x := h.1 A B eq
          have y := (law.1 F f).1 A B a eq
          exact ⟨fun z => ⟨x.mp z.1,y.mp z.2⟩,fun z => ⟨x.mpr z.1,y.mpr z.2⟩⟩
        intro A a
        rcases h.2 A a with x|nx
        · rcases (law.1 F f).2 A a with y|ny
          · exact .inl ⟨x,y⟩
          exact .inr (fun z => ny z.2)
        exact .inr (fun z => nx z.1)
      intro F G f g eq A a
      have y := law.2 F G f g eq A a
      exact ⟨fun z => ⟨z.1,y.mp z.2⟩,fun z => ⟨z.1,y.mpr z.2⟩⟩
    have full := test V law
    have part := test J valid
    let bad := fun F => finds m S (V F) ∧ ¬ finds m S (J F)
    have check : clear d R bad := by
      constructor
      · intro F f
        rcases full.1 F f with x|nx
        · rcases part.1 F f with y|ny
          · exact .inr (fun z => z.2 y)
          exact .inl ⟨x,ny⟩
        exact .inr (fun z => nx z.1)
      intro F G f g eq
      have x := full.2 F G f g eq
      have y := part.2 F G f g eq
      exact ⟨fun z => ⟨x.mp z.1,fun p => z.2 (y.mpr p)⟩,
        fun z => ⟨x.mpr z.1,fun p => z.2 (y.mp p)⟩⟩
    rcases resolve bad check with ⟨F,f,x,ny⟩|none
    · exact .inr (fun all => ny (all F f x))
    refine .inl ?_
    intro F f x
    rcases part.1 F f with y|ny
    · exact y
    exact (none ⟨F,f,x,ny⟩).elim
  intro H K _ _ same
  constructor
  · intro all F f x
    obtain ⟨A,a,h,y⟩ := all F f x
    exact ⟨A,a,(same A a).mp h,y⟩
  intro all F f x
  obtain ⟨A,a,k,y⟩ := all F f x
  exact ⟨A,a,(same A a).mpr k,y⟩

#print axioms branch_span_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
