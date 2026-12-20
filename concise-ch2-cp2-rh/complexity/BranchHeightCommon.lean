import BranchHeightTop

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

/-- Decide whether a single candidate works on all successful inputs
    in a definite context. Each proposed candidate is tested by ruling
    out a successful input there on which it fails. -/
theorem branch_height_common (Q : X → X → Prop) (e o : X) (ee : Q e e) :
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
    let unanimous := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (C : (((X → X → Prop) → Prop) → Prop)) =>
      ∃ A, level m S A ∧ ∀ F, binary d R F → C F → finds m S (V F) → V F A
    ∀ d R, resolves d R → ∀ m S, SameViews Q S → ∀ pick, rule m pick →
      ∀ V, legal d R m S V → ∀ C, clear d R C →
        unanimous d R m S V C ∨ ¬ unanimous d R m S V C := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds rule
  intro clear resolves unanimous d R resolve m S s pick select V law C ctx
  obtain ⟨reg,same,_⟩ := branch_fiber_restrict Q e o d R m S V
  have restricted := reg.mp law
  have read := (branch_fiber_boolean Q e o ee d R m S _ restricted pick select s).2.2
  have full : clear d R (fun F => finds m S (V F)) := by
    constructor
    · intro F f
      rcases read.1 F f with yes|no
      · exact .inl ((same F).mpr yes)
      exact .inr (fun hit => no ((same F).mp hit))
    intro F G f g eq
    exact (same F).trans ((read.2 F G f g eq).trans (same G).symm)
  let good := fun A : X → X → Prop =>
    ∀ F, binary d R F → C F → finds m S (V F) → level m S A ∧ V F A
  have test : binary m S good := by
    constructor
    · intro A B eq
      exact ⟨fun all F f c x => ((restricted.1 F f).1 A B eq).mp (all F f c x),
        fun all F f c x => ((restricted.1 F f).1 A B eq).mpr (all F f c x)⟩
    intro A a
    let bad := fun F => C F ∧ finds m S (V F) ∧ ¬ V F A
    have check : clear d R bad := by
      constructor
      · intro F f
        rcases ctx.1 F f with c|nc
        · rcases full.1 F f with x|nx
          · rcases (law.1 F f).2 A a with y|ny
            · exact .inr (fun z => z.2.2 y)
            exact .inl ⟨c,x,ny⟩
          exact .inr (fun z => nx z.2.1)
        exact .inr (fun z => nc z.1)
      intro F G f g eq
      have c := ctx.2 F G f g eq
      have x := full.2 F G f g eq
      have y := law.2 F G f g eq A a
      exact ⟨fun z => ⟨c.mp z.1,x.mp z.2.1,fun p => z.2.2 (y.mpr p)⟩,
        fun z => ⟨c.mpr z.1,x.mpr z.2.1,fun p => z.2.2 (y.mp p)⟩⟩
    rcases resolve bad check with ⟨F,f,c,x,ny⟩|none
    · exact .inr (fun all => ny (all F f c x).2)
    refine .inl ?_
    intro F f c x
    rcases (law.1 F f).2 A a with y|ny
    · exact ⟨a,y⟩
    exact (none ⟨F,f,c,x,ny⟩).elim
  obtain ⟨a,hit,_⟩ := select S good s test
  rcases test.2 _ a with yes|no
  · exact .inl ⟨_,a,fun F f c x => (yes F f c x).2⟩
  refine .inr ?_
  rintro ⟨A,u,all⟩
  exact no (hit.mpr ⟨A,u,fun F f c x => ⟨u,all F f c x⟩⟩)

#print axioms branch_height_common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
