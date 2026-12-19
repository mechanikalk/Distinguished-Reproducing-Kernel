import BranchNamedReturn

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

/-- Determine the input of one requested cell before any prohibitions
    are given. When the target is eligible, all its names refer to
    just one parent. With single-column checks one such name suffices. -/
theorem branch_overlay_support (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let seen := fun d R (H : (X → X → Prop) → Prop) (B C : X → Prop) =>
      ∀ j, level d R (target Q e j) → H (target Q e j) → (B j ↔ C j)
    let single := fun m R (B : X → Prop) =>
      binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
      ∀ U, level m R U → (∃ j, query Q e j U) ∧
        ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
    let overlay := fun m R B (T : X → X → Prop) i j =>
      T i j ∨ level m R (target Q i j) ∧ avoids B (target Q i j)
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ T i j,
        (∀ B, overlay m R B T i j ↔ T i j) ∨
        ∃ A k, level d R A ∧ equal (target Q e k) A ∧
          (∀ B, single m R B → (overlay m R B T i j ↔ T i j ∨ ¬ B k)) ∧
          ∀ B C, binary m R (avoids B) → binary m R (avoids C) →
            seen d R (equal A) B C → (overlay m R B T i j ↔ overlay m R C T i j) := by
  intro equal move stage level stable binary query target avoids seen single overlay d m hd dd R r T i j
  have hm := branch_add w hd hd dd
  rcases (branch_query_test w ee back face sq miss m hm R Q r (views_self Q) i j).1 with u|no
  · right
    obtain ⟨v,a⟩ := (branch_project w d m hd dd R _).mp u
    have ok := branch_table_test w ee d R _ a
    have check := (branch_answer_support w ee back face sq miss turn d m hd dd R r _ ok).1 _ u
    obtain ⟨k,eq⟩ := (branch_target_cover w ee back face sq miss _ (views_product w.1 v v)).1
    have hit := ((branch_query w ee back face sq miss Q (views_self Q) e k).2.2 _ v).mpr eq
    refine ⟨_,k,a,eq,?_,?_⟩
    · intro B b
      have step := (b.2.2 _ u).2 k hit
      constructor
      · rintro (p|p)
        · exact .inl p
        exact .inr (step.mp p.2)
      rintro (p|p)
      · exact .inl p
      exact .inr ⟨u,step.mpr p⟩
    intro B C b c same
    have step := check.mpr (fun _ _ => Iff.rfl) B C b c same
    constructor
    · rintro (p|p)
      · exact .inl p
      exact .inr ⟨u,step.mp p.2⟩
    rintro (p|p)
    · exact .inl p
    exact .inr ⟨u,step.mpr p.2⟩
  exact .inl (fun _ => ⟨fun h => h.resolve_right (fun p => no p.1),fun h => .inl h⟩)

#print axioms branch_overlay_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
