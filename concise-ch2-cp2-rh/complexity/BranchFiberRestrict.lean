import BranchFiberVerify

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

/-- Restricting the test to eligible candidates preserves verification,
    common witnesses, actual choices and decoders. -/
theorem branch_fiber_restrict (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let regular := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → binary m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
      (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
      ∀ A, level m S A → H A ∨ ¬ H A
    let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let restrictTo := fun m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (F : ((X → X → Prop) → Prop)) A =>
      level m S A ∧ V F A
    let preserves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → sameOn m S (V F) (V G)
    let common := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A =>
      ∀ G, binary d R G → equal (Y F) (Y G) → finds m S (V G) → V G A
    let shared := fun d R m S V Y =>
      ∀ F, binary d R F → ∃ A, level m S A ∧ common d R m S V Y F A
    let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let coherent := fun get : (X → X → Prop) → X → X → Prop =>
      ∀ A B, equal A B → equal (get A) (get B)
    let recoversHit := fun d R m S V (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∃ get, coherent get ∧ serves d R m S V (fun F => get (Y F))
    ∀ d R m S V, (legal d R m S V ↔ regular d R m S (restrictTo m S V)) ∧
      (∀ F, finds m S (V F) ↔ finds m S (restrictTo m S V F)) ∧
      (∀ Y, preserves d R m S V Y ↔ preserves d R m S (restrictTo m S V) Y) ∧
      (∀ Y, shared d R m S V Y ↔ shared d R m S (restrictTo m S V) Y) ∧
      (∀ W, serves d R m S V W ↔ serves d R m S (restrictTo m S V) W) ∧
      (∀ Y, recoversHit d R m S V Y ↔ recoversHit d R m S (restrictTo m S V) Y) := by
  intro equal move stage level stable binary sameOn finds regular admissibleAnswers legal
  intro restrictTo preserves common shared serves coherent recoversHit
  intro d R m S V
  let B := restrictTo m S V
  have pin (F : (X → X → Prop) → Prop) (A : X → X → Prop) (a : level m S A) :
      V F A ↔ B F A := ⟨fun p => ⟨a,p⟩,fun p => p.2⟩
  have hit (F : (X → X → Prop) → Prop) : finds m S (V F) ↔ finds m S (B F) := by
    constructor
    · rintro ⟨A,a,p⟩
      exact ⟨A,a,(pin F A a).mp p⟩
    rintro ⟨A,a,p⟩
    exact ⟨A,a,(pin F A a).mpr p⟩
  have same (F G : (X → X → Prop) → Prop) : sameOn m S (V F) (V G) ↔ sameOn m S (B F) (B G) :=
    ⟨fun h A a => (pin F A a).symm.trans ((h A a).trans (pin G A a)),
      fun h A a => (pin F A a).trans ((h A a).trans (pin G A a).symm)⟩
  have out (W : (((X → X → Prop) → Prop) → X → X → Prop)) : serves d R m S V W ↔ serves d R m S B W :=
    ⟨fun ok F f => ⟨(ok F f).1,fun h => (pin F _ (ok F f).1).mp ((ok F f).2 ((hit F).mpr h))⟩,
      fun ok F f => ⟨(ok F f).1,fun h => (pin F _ (ok F f).1).mpr ((ok F f).2 ((hit F).mp h))⟩⟩
  refine ⟨?_,hit,fun _ => ⟨fun h F G f g eq => (same F G).mp (h F G f g eq),
    fun h F G f g eq => (same F G).mpr (h F G f g eq)⟩,?_,out,?_⟩
  · constructor
    · intro reg
      refine ⟨?_,fun F G f g eq => (same F G).mp (reg.2 F G f g eq)⟩
      intro F f
      constructor
      · intro A U eq
        have rev : equal U A := fun i j => (eq i j).symm
        exact ⟨fun h => ⟨branch_change Q e o m S _ _ h.1 eq,((reg.1 F f).1 _ _ h.1 eq).mp h.2⟩,
          fun h => ⟨branch_change Q e o m S _ _ h.1 rev,((reg.1 F f).1 _ _ h.1 rev).mp h.2⟩⟩
      intro A a
      rcases (reg.1 F f).2 A a with y|n
      · exact .inl ⟨a,y⟩
      exact .inr (fun h => n h.2)
    intro reg
    refine ⟨?_,fun F G f g eq => (same F G).mpr (reg.2 F G f g eq)⟩
    intro F f
    refine ⟨fun A U a eq => (pin F A a).trans (((reg.1 F f).1 _ _ eq).trans
      (pin F U (branch_change Q e o m S _ _ a eq)).symm),?_⟩
    intro A a
    rcases (reg.1 F f).2 A a with y|n
    · exact .inl y.2
    exact .inr (fun p => n ⟨a,p⟩)
  · intro Y
    constructor
    · intro law F f
      obtain ⟨A,a,ok⟩ := law F f
      exact ⟨A,a,fun G g eq h => ⟨a,ok G g eq ((hit G).mpr h)⟩⟩
    intro law F f
    obtain ⟨A,a,ok⟩ := law F f
    exact ⟨A,a,fun G g eq h => (ok G g eq ((hit G).mp h)).2⟩
  intro Y
  constructor
  · rintro ⟨get,keep,law⟩
    exact ⟨get,keep,(out _).mp law⟩
  rintro ⟨get,keep,law⟩
  exact ⟨get,keep,(out _).mpr law⟩

#print axioms branch_fiber_restrict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
