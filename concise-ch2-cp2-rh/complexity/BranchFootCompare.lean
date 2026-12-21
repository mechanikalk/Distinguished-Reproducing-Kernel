import BranchFootBudget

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

/-- At every generated scale, transferring raw questions into the
    broader collection and back preserves exactly the same families. The
    two directions allow a quadratic change of the shared allowance. -/
theorem branch_foot_compare (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let off := fun _ : X → X → Prop => ¬ Q e e
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let room := fun (B : X → X → Prop) i j =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧
        ¬ ro_less Q e o k i ∧ ¬ ro_less Q e o h j
    let oneBudget := fun (_ : X) k h => SameRow Q k e ∧ SameRow Q h e
    let combinedBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ IntrinsicSum Q i a k ∧ IntrinsicSum Q j b h
    let generated := fun (L : (X → X → X → Prop) → Prop) B =>
      ∀ P : (X → X → X → Prop) → Prop, P oneBudget → (∀ A, L A → P A) →
        (∀ A C, P A → P C → P (combinedBudget A C)) → P B
    let works := fun t (P : X → X → (X → X → Prop) → X → X → (X → X → Prop) →
        (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → Prop)
        (test : X → (X → X → Prop) → X → (X → X → Prop) →
        (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → (X → X → Prop) → Prop)
        (B : X → X → X → Prop) =>
      ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
        P n d R a m S V → test d R m S V (B n)
    let baseBudget := fun (size : X → X → Prop) n k h => size n k ∧ SameRow Q k h
    let productBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ am_mul Q e o i a k ∧ am_mul Q e o j b h
    let underBudget := fun (A C : X → X → X → Prop) =>
      ∀ n k h, rc_count Q e o n → rc_count Q e o k → rc_count Q e o h → C n k h → room (A n) k h
    let computed := fun size B => ∀ P : (X → X → X → Prop) → Prop,
      P oneBudget → P (baseBudget size) →
      (∀ A C, P A → P C → P (combinedBudget A C)) →
      (∀ A C, P A → P C → P (productBudget A C)) →
      (∀ A C, P A → underBudget A C → P C) → P B
    let byDepth := fun (H : X → (X → X → Prop) → X → (X → X → Prop) →
        (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → X → Prop)
        d R m S V (B : X → X → Prop) =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ H d R m S V k
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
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
    let atScale := fun t L P H => ∃ B, generated L B ∧ works t P (byDepth H) B
    let respectsMarks := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
      ∀ F G, oneSource d R F → oneSource d R G → sameOn d R F G → (B F ↔ B G)
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    let twinSteps := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i j A, rc_count Q e o i → IntrinsicSum Q i e j → P i A →
          P j (fun U => ReadThrough gate (A U) (A U))) → P h J
    let twinReading := fun d R i (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ m J x y, IntrinsicSum Q d d m ∧ twinSteps i J ∧
        ∀ F, oneSource d R F → (J (bothChildren m R F) x y ↔ B F)
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let throughStage := fun d R h B => ∃ i, within h i ∧ twinReading d R i B
    let stagedCheck := fun h d R m S V k => verification (oneSource d R) (throughStage d R h) k m S V
    let stagedMake := fun h d R m S V k => construction (oneSource d R) (throughStage d R h) k m S V
    let stagedDecide := fun h d R m S V k => decision (oneSource d R) (throughStage d R h) k m S V
    let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
    let rawSlots := fun k (H : X → X → X → Prop) =>
      (∀ u, rc_count Q e o u → ro_less Q e o u k → ∃ x y, H u x y) ∧
      ∀ u v x y z l, H u x y → H v z l → SameRow Q u v →
        ∀ A, atGate A x y → atGate A z l
    let rawHit := fun k (H : X → X → X → Prop) (B : X → X → Prop) =>
      ∃ u x y, rc_count Q e o u ∧ ro_less Q e o u k ∧ H u x y ∧ B x y
    let nearBlank := fun d R b P => respectsMarks d R P ∧
      ∃ m H, IntrinsicSum Q d d m ∧ rawSlots b H ∧
        ∀ F, oneSource d R F → ¬ rawHit b H (bothChildren m R F) → (P off ↔ P F)
    let footCheck := fun d R m S V k => verification (oneSource d R) (nearBlank d R k) k m S V
    let footMake := fun d R m S V k => construction (oneSource d R) (nearBlank d R k) k m S V
    let footDecide := fun d R m S V k => decision (oneSource d R) (nearBlank d R k) k m S V
    ∀ t, IntrinsicSum Q e e t → ∀ size P,
      (atScale t (computed size) P footCheck ↔ atScale t (computed size) P (stagedCheck o)) ∧
      (atScale t (computed size) P footMake ↔ atScale t (computed size) P (stagedMake o)) ∧
      (atScale t (computed size) P footDecide ↔ atScale t (computed size) P (stagedDecide o)) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro blank named root off contact appears oneSource room oneBudget combinedBudget
  intro generated works baseBudget productBudget underBudget computed byDepth raw inquiries agreeable
  intro delivers markedBit candidate verification construction decision atScale respectsMarks gate twin
  intro represents siblings bothChildren twinSteps twinReading within throughStage stagedCheck stagedMake stagedDecide
  intro atGate rawSlots rawHit nearBlank footCheck footMake footDecide
  intro t two size P
  let Test := X → (X → X → Prop) → X → (X → X → Prop) →
    (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → X → Prop
  have result (A C : Test)
      (down : ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R → ∀ m S V k l,
        rc_count Q e o k → rc_count Q e o l → am_mul Q e o k k l →
        A d R m S V k → C d R m S V l)
      (up : ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R → ∀ m S V k,
        rc_count Q e o k → C d R m S V k → A d R m S V k) :
      atScale t (computed size) P A ↔ atScale t (computed size) P C := by
    constructor
    · rintro ⟨B,gen,work⟩
      refine ⟨productBudget B B,branch_foot_budget Q e o size B gen,?_⟩
      intro n d nd R r a m am S s V law member
      obtain ⟨k,u,hk,hu,offer,act⟩ := work n d nd R r a m am S s V law member
      obtain ⟨l,hl,kk⟩ := branch_foot_product w k k hk hk
      obtain ⟨v,hv,uu⟩ := branch_foot_product w u u hu hu
      exact ⟨l,v,hl,hv,⟨k,u,k,u,hk,hu,hk,hu,offer,offer,kk,uu⟩,
        down n d nd R r m S V k l hk hl kk act⟩
    rintro ⟨B,gen,work⟩
    refine ⟨B,gen,?_⟩
    intro n d nd R r a m am S s V law member
    obtain ⟨k,u,hk,hu,offer,act⟩ := work n d nd R r a m am S s V law member
    exact ⟨k,u,hk,hu,offer,up n d nd R r m S V k hk act⟩
  refine ⟨result footCheck (stagedCheck o) ?_ ?_,
    result footMake (stagedMake o) ?_ ?_,result footDecide (stagedDecide o) ?_ ?_⟩
  · intro n d nd R r m S V k l hk hl kk check T h
    exact branch_foot_transfer w ee back face sq miss turn t n d two nd R r
      k k l hk hl kk _ (check T h)
  · intro n d nd R r m S V k hk check T h
    exact branch_foot_embed w ee back face sq miss turn t n d two nd R r k hk _ (check T h)
  · intro n d nd R r m S V k l hk hl kk
    exact branch_foot_transfer w ee back face sq miss turn t n d two nd R r k k l hk hl kk _
  · intro n d nd R r m S V k hk
    exact branch_foot_embed w ee back face sq miss turn t n d two nd R r k hk _
  · intro n d nd R r m S V k l hk hl kk
    exact branch_foot_transfer w ee back face sq miss turn t n d two nd R r k k l hk hl kk _
  intro n d nd R r m S V k hk
  exact branch_foot_embed w ee back face sq miss turn t n d two nd R r k hk _

#print axioms branch_foot_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
