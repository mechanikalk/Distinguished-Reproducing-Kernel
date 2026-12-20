import BranchHeightDefinite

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

/-- A bound on all supplied candidates is definite. Test
    whether any candidate exceeds it. Agreement of candidates
    transports a reading without changing the underlying path. -/
theorem branch_height_all (Q : X → X → Prop) (e o : X) :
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
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let direct := fun d R k W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → P i Y → P i Z →
          (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
          P j V) → P k W
    let reports := fun d R B k => ∃ Y, direct d R k Y ∧ reads d R Y B
    let rangeTest := fun (H : X → Prop) d =>
      (∀ k, rc_count Q e o k → H k ∨ ¬ H k) ∧
      (∀ i j, rc_count Q e o i → rc_count Q e o j → ¬ ro_less Q e o j i → H i → H j) ∧ H d
    let checkedAt := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) k =>
      ∀ A, level m S A → reports d R (fun F => V F A) k
    ∀ d R m S, SameViews Q S → ∀ pick, rule m pick → ∀ V, legal d R m S V →
      (∀ A, level m S A → rangeTest (reports d R (fun F => V F A)) d) →
        rangeTest (checkedAt d R m S V) d := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro rule reads direct reports rangeTest checkedAt
  intro d R m S s pick select V ok tests
  refine ⟨?_,fun i j hi hj le works A a => (tests A a).2.1 i j hi hj le (works A a),
    fun A a => (tests A a).2.2⟩
  intro k hk
  let bad := fun A => level m S A ∧ ¬ reports d R (fun F => V F A) k
  have send (A U : X → X → Prop) (a : level m S A) (eq : equal A U) :
      reports d R (fun F => V F A) k → reports d R (fun F => V F U) k := by
    rintro ⟨Y,path,read⟩
    have v := branch_change Q e o m S A U a eq
    refine ⟨Y,path,fun F f => (ok.1 F f).2 U v,?_⟩
    intro F G f g agree
    exact ((ok.1 F f).1 A U a eq).symm.trans ((read.2 F G f g agree).trans
      ((ok.1 G g).1 A U a eq))
  have keep (A U : X → X → Prop) (eq : equal A U) (x : bad A) : bad U := by
    have u := branch_change Q e o m S A U x.1 eq
    exact ⟨u,fun y => x.2 (send U A u (fun i j => (eq i j).symm) y)⟩
  have dec : binary m S bad := by
    refine ⟨fun A U eq => ⟨keep A U eq,keep U A (fun i j => (eq i j).symm)⟩,?_⟩
    intro A a
    rcases (tests A a).1 k hk with y|n
    · exact .inr (fun h => h.2 y)
    exact .inl ⟨a,n⟩
  obtain ⟨a,law,_⟩ := select S bad s dec
  rcases dec.2 _ a with yes|no
  · exact .inr (fun all => yes.2 (all _ a))
  refine .inl ?_
  intro A u
  rcases (tests A u).1 k hk with p|np
  · exact p
  exact (no (law.mpr ⟨A,u,u,np⟩)).elim

#print axioms branch_height_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
