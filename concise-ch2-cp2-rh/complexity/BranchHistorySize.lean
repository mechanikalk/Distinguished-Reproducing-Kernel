import BranchHistory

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

/-- If a result supplies a witness, histories of distinct singleton
    inputs cannot agree. If it also distinguishes failure, the empty
    input requires one more history. -/
theorem branch_history_size (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level d R (get T) ∧ (finds d R F → F (get T))
    let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
    let traces := fun d R m (Y W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → level m Q (Y F)) ∧
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (W F) (W G)
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ d m, rc_count Q e o d → ∀ R, indexed d (level d R) →
      ∀ Y W, traces d R m Y W → selects d R W →
        (∃ H, indexed d H ∧ ∀ T, H T → level m Q T) ∧
        (separates d R W → ∀ p, IntrinsicSum Q d e p →
          ∃ H, indexed p H ∧ ∀ T, H T → level m Q T) := by
  intro equal move stage level stable binary finds off selects separates traces indexed
  intro d m hd R catalogue Y W trace pick
  obtain ⟨get,rule⟩ := pick
  have single (A : X → X → Prop) (a : level d R A) := branch_table_test w ee d R A a
  have found (A : X → X → Prop) (a : level d R A) : finds d R (equal A) :=
    ⟨A,a,fun _ _ => Iff.rfl⟩
  have distinct (A B : X → X → Prop) (a : level d R A) (b : level d R B)
      (eq : equal (Y (equal A)) (Y (equal B))) : equal A B := by
    have out := trace.2 _ _ (single A a) (single B b) eq
    have x := (rule _ (single A a) _ out).2 (found A a)
    have y := (rule _ (single B b) (W (equal B)) (fun _ _ => Iff.rfl)).2 (found B b)
    exact fun i j => (x i j).trans (y i j).symm
  obtain ⟨H,size,hit⟩ := branch_distinct_images w d hd _ catalogue (fun A => Y (equal A)) distinct
  have sub (T : X → X → Prop) (t : H T) : level m Q T := by
    obtain ⟨A,a,eq⟩ := hit T t
    exact branch_change Q e o m Q _ _ (trace.1 _ (single A a)) eq
  refine ⟨⟨H,size,sub⟩,?_⟩
  intro sep p step
  have blank : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
  have fresh (T : X → X → Prop) (t : H T) (h : equal (Y off) T) : False := by
    obtain ⟨A,a,eq⟩ := hit T t
    have test := single A a
    exact sep _ test (trace.2 _ _ blank test (fun i j => (h i j).trans (eq i j).symm)) (found A a)
  refine ⟨_,branch_insert w d p hd step H size (Y off) fresh,?_⟩
  rintro T (t|t)
  · exact sub T t
  exact branch_change Q e o m Q _ _ (trace.1 off blank) t

#print axioms branch_history_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
