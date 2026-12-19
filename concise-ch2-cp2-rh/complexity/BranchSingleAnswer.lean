import BranchExclusions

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

/-- The forbidden columns obtained from a test are definite. On
    a submitted candidate any one of its positive unit questions
    suffices to check the conjunction of all the prohibitions. -/
theorem branch_single_answer (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let single := fun m R (B : X → Prop) =>
      binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
      ∀ U, level m R U → (∃ j, query Q e j U) ∧
        ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ F, binary d R F → single m R (forbid d R F) := by
  intro equal move stage level stable binary query target forbid avoids single d m hd dd R r F f
  obtain ⟨bits,b,read,_⟩ := branch_exclusions w ee back face sq miss turn d m hd dd R r F f
  refine ⟨b,bits,?_⟩
  intro U u
  obtain ⟨v,a⟩ := (branch_project w d m hd dd R U).mp u
  have test (j : X) := (branch_query w ee back face sq miss Q (views_self Q) e j).2.2 U v
  obtain ⟨j,h⟩ := (branch_target_cover w ee back face sq miss _ (views_product w.1 v v)).1
  refine ⟨⟨j,(test j).mpr h⟩,?_⟩
  intro k p
  have eq := (test k).mp p
  have z := branch_change Q e o d R _ _ a (fun i j => (eq i j).symm)
  refine ⟨fun yes bad => yes k bad p,?_⟩
  intro no
  exact (read U u).mpr ((f.1 _ _ eq).mp ((f.2 _ z).resolve_right (fun bad => no ⟨z,bad⟩)))

#print axioms branch_single_answer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
