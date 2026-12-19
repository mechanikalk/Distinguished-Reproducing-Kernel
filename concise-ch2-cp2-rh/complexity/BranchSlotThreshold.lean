import BranchSlotSupplied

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

/-- A single relation that needs every parent answer fixes the
    threshold over all candidate levels. The zero case has its own
    proof. The positive cases permit a separate check for each
    supplied candidate. -/
theorem branch_slot_threshold (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → named (W F)
    let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
    let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
    let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, C F → B F ∨ ¬ B F) ∧
      ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
    let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
    let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      (∀ F, C F → named (W F)) ∧
      ∀ F, C F → ∀ i j, ∃ M, S M ∧
        ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
    let flexible := fun k h C L W =>
      ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
        (∀ i a D S V U, fresh D S V → P i a D (enlarge D S V) U → P i a D S U) →
        (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
        (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e b →
          S M → probe D M B →
          P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
          routes D B Y Z V → P j b D S V) → P k h C L W
    let pathAt := fun d R k h Y => flexible k h (binary d R) (offers d R) Y
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
      (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
      ∀ A, level m S A → H A ∨ ¬ H A
    let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let solvesAt := fun d R m S k h V =>
      ∃ W, pathAt d R k h W ∧ serves d R m S V W
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let checksGiven := fun d R m S k h (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      ∀ A, level m S A → ∃ Y, pathAt d R k h Y ∧ reads d R Y (fun F => V F A)
    let retains := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → sameOn d R F G
    let completeAt := fun d R k h =>
      ∃ Y, pathAt d R k h Y ∧ retains d R Y
    let matchesAt := fun t d R k h =>
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
        checksGiven d R m S k h V → solvesAt d R m S k h V
    let matchesQuestions := fun t d R h =>
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
        (∃ k, rc_count Q e o k ∧ checksGiven d R m S k h V) →
          ∃ k, rc_count Q e o k ∧ solvesAt d R m S k h V
    ∀ t d R, IntrinsicSum Q e e t → rc_count Q e o d → completeAt d R d d →
      ∀ z, rpow_at Q e o t d z → ∀ V, legal d R z Q V →
        checksGiven d R z Q d e V →
        (∀ k h, solvesAt d R z Q k h V → ¬ ro_less Q e o h d) →
        ∀ h, rc_count Q e o h →
          (matchesQuestions t d R h ↔ SameRow Q h o ∨ ¬ ro_less Q e o h d) ∧
          ∀ k, rc_count Q e o k → ¬ ro_less Q e o k d →
            (matchesAt t d R k h ↔ SameRow Q h o ∨ ¬ ro_less Q e o h d) := by
  intro equal move stage level stable binary derives cells blank named supplied offers enlarge mix
  intro probe routes fresh flexible pathAt sameOn admissibleAnswers legal finds serves solvesAt
  intro reads checksGiven retains completeAt matchesAt matchesQuestions
  intro t d R two hd all z count V law check need h hh
  let enough := SameRow Q h o ∨ ¬ ro_less Q e o h d
  have give (k : X) (hk : rc_count Q e o k) (kd : ¬ ro_less Q e o k d)
      (high : ¬ ro_less Q e o h d)
      (a m : X) (power : rpow_at Q e o t a m) (S : X → X → Prop) (s : SameViews Q S)
      (B : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (ok : legal d R m S B) : solvesAt d R m S k h B := by
    obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t a m two power
    obtain ⟨W,path,out⟩ :=
      (branch_fiber_universal w ee back face sq miss d R all m S s pick rule B).2.2 ok
    exact ⟨W,branch_slot_pad w d d _ _ W path k h hk hh kd high,out⟩
  have fixed (k : X) (hk : rc_count Q e o k) (kd : ¬ ro_less Q e o k d) :
      enough → matchesAt t d R k h := by
    intro bound a m power S s B ok tests
    rcases bound with zero|high
    · obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t a m two power
      have small := branch_slot_zero w ee d R m S s pick rule B ok k h hk hh (.inr zero)
      exact small.1.mpr (small.2 tests)
    exact give k hk kd high a m power S s B ok
  have witness (k : X) (hk : rc_count Q e o k) (kd : ¬ ro_less Q e o k d)
      (positive : ¬ SameRow Q h o) : checksGiven d R z Q k h V := by
    intro A a
    obtain ⟨Y,path,read⟩ := check A a
    exact ⟨Y,branch_slot_pad w d e _ _ Y path k h hk hh kd
      (fun lt => positive (branch_first w hh lt)),read⟩
  have self := (branch_bounds w d hd).2.1.2
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro free
    rcases rc_cases hh with zero|⟨i,hi,step⟩
    · exact .inl zero
    obtain ⟨k,_,out⟩ := free d z count Q (views_self Q) V law
      ⟨d,hd,witness d hd self (roc_live w hi step)⟩
    exact .inr (need k h out)
  · intro bound a m power S s B ok
    rintro ⟨k,hk,tests⟩
    rcases bound with zero|high
    · obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t a m two power
      have small := branch_slot_zero w ee d R m S s pick rule B ok k h hk hh (.inr zero)
      exact ⟨k,hk,small.1.mpr (small.2 tests)⟩
    exact ⟨d,hd,give d hd self high a m power S s B ok⟩
  intro k hk kd
  refine ⟨?_,fixed k hk kd⟩
  intro transfer
  rcases rc_cases hh with zero|⟨i,hi,step⟩
  · exact .inl zero
  exact .inr (need k h (transfer d z count Q (views_self Q) V law
    (witness k hk kd (roc_live w hi step))))

#print axioms branch_slot_threshold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
