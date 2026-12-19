import BranchRootChoice
import BranchSingleAnswer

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

/-- Simultaneous negative answers to the unit questions express
    exactly the definite tests that descend through the paired reading.
    The forbidden columns in the forward direction are themselves
    definite, including columns outside the family. -/
theorem branch_negative_form (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let factors := fun d R (F : (X → X → Prop) → Prop) =>
      ∃ G, stable G ∧ ∀ U, level d R U → (F U ↔ G (paired U))
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let single := fun m R (B : X → Prop) =>
      binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
      ∀ U, level m R U → (∃ j, query Q e j U) ∧
        ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ F, binary m R F →
        (factors m R F ↔ ∃ B : X → Prop, single m R B ∧
          ∀ U, level m R U → (F U ↔ avoids B U)) := by
  intro equal move stage level stable binary opposite cross paired factors query avoids single
  intro d m hd dd R r F f
  have law := branch_factor_test w ee back face sq miss d m hd dd R F f.1
  constructor
  · intro smaller
    have pass := law.2.2.mp smaller
    obtain ⟨_,step⟩ := branch_root_choice w ee back face sq miss turn
    have g := (step d m hd dd R F f).1
    obtain ⟨_,_,test,_⟩ := branch_exclusions w ee back face sq miss turn d m hd dd R r _ g
    refine ⟨_,branch_single_answer w ee back face sq miss turn d m hd dd R r _ g,?_⟩
    intro U u
    obtain ⟨v,a⟩ := (branch_project w d m hd dd R U).mp u
    exact (pass _ a U ⟨v,fun _ _ => Iff.rfl⟩).trans (test U u).symm
  rintro ⟨B,_,test⟩
  apply law.1.mpr
  intro U u
  obtain ⟨v,a⟩ := (branch_project w d m hd dd R U).mp u
  have z := (branch_crossing w ee back face sq miss U v).2.2.2.2
  have c := (branch_root_level w d m hd dd R _ _ z).mpr a
  have cmp (j : X) : query Q e j U ↔ query Q e j (cross U) := by
    have read := (branch_query w ee back face sq miss Q (views_self Q) e j).2.2
    exact (read U v).trans (Iff.trans
      ⟨fun eq i k => (eq i k).trans (z.2 i k).symm,
       fun eq i k => (eq i k).trans (z.2 i k)⟩ (read _ z.1).symm)
  exact (test U u).trans (Iff.trans
    ⟨fun yes j ban hit => yes j ban ((cmp j).mpr hit),
     fun yes j ban hit => yes j ban ((cmp j).mp hit)⟩ (test _ c).symm)

#print axioms branch_negative_form
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
