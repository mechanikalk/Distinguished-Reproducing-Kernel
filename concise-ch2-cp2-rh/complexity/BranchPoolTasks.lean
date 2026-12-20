import BranchPoolCompare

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

/-- The same legal requests at the same unit have
    the parent observation bound. On paired children the
    criterion for each request is the individual one. -/
theorem branch_pool_tasks (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
      (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
      ∀ A, level m S A → H A ∨ ¬ H A
    let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let productAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (ReadThrough Q (W F) (Y F) i j ↔ finds d R F)
    let matchAt := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j F x =>
      move (W F) i x ∧ Y F x j
    let rowTests := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j
        (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ x, ∀ F, B F ↔ matchAt W Y i j F x
    let cellTests := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop)
        (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ u v, (∀ F, B F ↔ W F u v) ∨ (∀ F, B F ↔ Y F u v)
    let inquiries := fun (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) h V =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → J B → P i Y → P i Z →
          (∀ F, C F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
          P j W) → P h V
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let delivers := fun C J h L => ∃ V, inquiries C J h V ∧ ∀ F, C F → agreeable L F (V F)
    let markedBit := fun (B : ((X → X → Prop) → Prop) → Prop) F (U : X → X → Prop) =>
      U e e ↔ B F
    let candidate := fun m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      level m S T ∧ (finds m S (V F) → V F T)
    let verification := fun C J h m S
        (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
      ∀ T, level m S T → delivers C J h (markedBit (fun F => V F T))
    let construction := fun C J h m S V => delivers C J h (candidate m S V)
    let decision := fun C J h m S V => delivers C J h (markedBit (fun F => finds m S (V F)))
    let tasks := fun t d R
        (P : X → (X → X → Prop) → (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop) =>
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V → P m S V
    let allTests := fun d R B =>
      ∃ W Y i j, takes d R (oneSource d R) W ∧ takes d R (oneSource d R) Y ∧
        productAt d R (oneSource d R) W Y i j ∧ (rowTests W Y i j B ∨ cellTests W Y B)
    let contactCheck := fun d R m S V h => verification (oneSource d R) (allTests d R) h m S V
    let contactMake := fun d R m S V h => construction (oneSource d R) (allTests d R) h m S V
    let contactDecide := fun d R m S V h => decision (oneSource d R) (allTests d R) h m S V
    let poolTerm := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        P (raw d R) → (∀ S, named S → P (fun _ => S)) →
        (∀ U, P U → P (fun F => flip (U F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let poolTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ W i j, poolTerm d R W ∧ ∀ F, binary d R F → (W F i j ↔ B F)
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let childTests := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ m W i j, IntrinsicSum Q d d m ∧ poolTerm m R W ∧
        ∀ F, binary d R F → (W (siblings F) i j ↔ B F)
    let parentCheck := fun d R m S V h => verification (oneSource d R) (poolTests d R) h m S V
    let parentMake := fun d R m S V h => construction (oneSource d R) (poolTests d R) h m S V
    let parentDecide := fun d R m S V h => decision (oneSource d R) (poolTests d R) h m S V
    let childCheck := fun d R m S V h => verification (oneSource d R) (childTests d R) h m S V
    let childMake := fun d R m S V h => construction (oneSource d R) (childTests d R) h m S V
    let childDecide := fun d R m S V h => decision (oneSource d R) (childTests d R) h m S V
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ j, IntrinsicSum Q n e j →
        tasks t d R (fun m S V =>
          (parentCheck d R m S V j ∧ parentMake d R m S V j ∧ parentDecide d R m S V j) ∧
          ∀ h, rc_count Q e o h →
            (childCheck d R m S V h ↔ contactCheck d R m S V h) ∧
            (childMake d R m S V h ↔ contactMake d R m S V h) ∧
            (childDecide d R m S V h ↔ contactDecide d R m S V h)) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro blank named localCells contact appears takes oneSource raw flip productAt
  intro matchAt rowTests cellTests inquiries agreeable delivers markedBit candidate verification construction
  intro decision tasks allTests contactCheck contactMake contactDecide poolTerm poolTests siblings childTests
  intro parentCheck parentMake parentDecide childCheck childMake childDecide
  intro t n d two power R r j step a m count S s V ok
  obtain ⟨check,make,report⟩ :=
    branch_source_tasks w ee back face sq miss turn t n d two power R r j step a m count S s V ok
  have keep := branch_pool_path w ee back face sq miss turn t n d two power R r j
  refine ⟨⟨fun U u => keep _ (check U u),keep _ make,keep _ report⟩,?_⟩
  intro h hh
  have law := branch_pool_compare w ee back face sq miss turn t n d two power R r h hh
  exact ⟨⟨fun asks U u => (law _).mp (asks U u),fun asks U u => (law _).mpr (asks U u)⟩,
    law _,law _⟩

#print axioms branch_pool_tasks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
