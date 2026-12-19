import BranchSlotPinned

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

/-- Return an accepted candidate without returning a history.
    Resolve the answer count for each relation and the comparison
    over all candidate levels. The allowances count questions and
    joins in the specified paths. No sectoral weight is assumed. -/
theorem branch_slot_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let hitsWithin := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b =>
      ∃ T : (X → X → Prop) → Prop, (∀ A, T A → level m S A) ∧
        (∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A) ∧
        ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k T
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let checksGiven := fun d R m S k h (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      ∀ A, level m S A → ∃ Y, pathAt d R k h Y ∧ reads d R Y (fun F => V F A)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let exclusions := fun d R F => avoids (forbid d R F)
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
    let pinned := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal (Y F) A
    let matchesAt := fun t d R k h =>
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
        checksGiven d R m S k h V → solvesAt d R m S k h V
    let matchesQuestions := fun t d R h =>
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
        (∃ k, rc_count Q e o k ∧ checksGiven d R m S k h V) →
          ∃ k, rc_count Q e o k ∧ solvesAt d R m S k h V
    let oneAnswer := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      ∃ A, level m S A ∧ ∀ F, binary d R F → finds m S (V F) → V F A
    ∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
      ∀ n, rc_count Q e o n → ∃ d p m z, rpow_at Q e o t n d ∧
        rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
        rpow_at Q e o t d z ∧ level d Q Q ∧ ∀ R, SameViews Q R →
        (∀ b, rc_count Q e o b →
          (hitsWithin d R m R (exclusions d R) b ↔ ¬ ro_less Q e o b d)) ∧
        (∃ Y, archive d R z Y ∧ legal d R z Q (pinned Y) ∧
          checksGiven d R z Q d e (pinned Y) ∧ solvesAt d R z Q d d (pinned Y) ∧
          (∀ k h, solvesAt d R z Q k h (pinned Y) →
            ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
          ∀ b, rc_count Q e o b →
            (hitsWithin d R z Q (pinned Y) b ↔ ¬ ro_less Q e o b z)) ∧
        (∀ h, rc_count Q e o h →
          (matchesQuestions t d R h ↔ SameRow Q h o ∨ ¬ ro_less Q e o h d) ∧
          ∀ k, rc_count Q e o k → ¬ ro_less Q e o k d →
            (matchesAt t d R k h ↔ SameRow Q h o ∨ ¬ ro_less Q e o h d)) ∧
        ∀ a, rc_count Q e o a → ∃ l, rpow_at Q e o t a l ∧
          ∀ S, SameViews Q S → (∃ A, level l S A) ∧ ∀ V, legal d R l S V →
          checksGiven d R l S d e V ∧
          (∀ k h, rc_count Q e o k → rc_count Q e o h →
            (SameRow Q k o ∨ SameRow Q h o) →
            (solvesAt d R l S k h V ↔ oneAnswer d R l S V) ∧
            (checksGiven d R l S k h V → oneAnswer d R l S V)) ∧
          ∀ h, rc_count Q e o h → ∃ b q, rpow_at Q e o t h b ∧
            rc_count Q e o q ∧ IntrinsicSum Q q e b ∧
            (hitsWithin d R l S V b ↔ ∃ k, solvesAt d R l S k h V) ∧
            (hitsWithin d R l S V b ↔ ∃ k, IntrinsicSum Q h p k ∧ solvesAt d R l S k h V) ∧
            (checksGiven d R l S e e V →
              (hitsWithin d R l S V b ↔ solvesAt d R l S q h V)) := by
  intro equal move stage level stable binary derives cells blank named supplied offers enlarge mix
  intro probe routes fresh flexible pathAt sameOn admissibleAnswers legal finds serves solvesAt
  intro indexed hitsWithin reads checksGiven query target forbid avoids exclusions fits reflects
  intro outputs archive pinned matchesAt matchesQuestions oneAnswer
  obtain ⟨t,two,zero,all⟩ := branch_fiber_rates w ee back face sq miss turn
  have ht := an_sum_axis w am_unit am_unit two
  refine ⟨t,two,zero,?_⟩
  intro n hn
  obtain ⟨d,p,m,power,hp,pd,dd,each⟩ := all n hn
  have hd := rc_succ hp pd
  obtain ⟨z,_,count,_⟩ := rpow_total w ht hd
  refine ⟨d,p,m,z,power,hp,pd,dd,count,branch_unit_return w d hd,?_⟩
  intro R r
  have price := each R r
  have complete := price.2.2.2.1
  obtain ⟨M,book⟩ := branch_local_archive w ee back face sq miss turn t n d z two power count R r
  obtain ⟨Y,path,full⟩ := branch_fiber_book Q e o d R complete z M book
  have sharp := branch_fiber_sharp Q e o d R price.2.2.2.2 z Y path full
  have unit := branch_unit_return w z (branch_power_cancel w two count).1
  have check := (branch_fiber_examples w ee d R z unit Y full.1).1
  have ok := ((branch_fiber_verify Q e o d R z Q (pinned Y) Y
    (fun F G f g => (full.2.1 F G f g).mpr)).mp check).1
  have suppliedV := branch_slot_supplied w ee back face sq miss t n d p z two power hp pd
    count R r
  have given := suppliedV z Q _ ok
  refine ⟨branch_slot_minimum w ee back face sq miss turn t n d m two power dd R r,
    ⟨Y,full,ok,given,sharp.1,sharp.2,branch_slot_pinned w ee t d z two count R Y full⟩,
    branch_slot_threshold w ee back face sq miss turn t d R two hd complete z count _
      ok given (fun k h out => (sharp.2 k h out).2),?_⟩
  intro a ha
  obtain ⟨l,_,pow,_⟩ := rpow_total w ht ha
  obtain ⟨pick,select⟩ := branch_uniform_choice w ee back face sq miss turn t a l two pow
  refine ⟨l,pow,?_⟩
  intro S s
  have live : ∃ A, level l S A := by
    have off : binary l S (fun _ => ¬ Q e e) :=
      ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun no => no ee)⟩
    exact ⟨_,(select S _ s off).1⟩
  refine ⟨live,?_⟩
  intro V law
  refine ⟨suppliedV _ _ _ law,branch_slot_zero w ee d R l S s pick select V law,?_⟩
  intro h hh
  obtain ⟨b,q,_,size,hq,qb,_,_⟩ := all h hh
  exact ⟨b,q,size,hq,qb,branch_slot_exact w ee back face sq miss turn t h b q two size hq qb
    n d p z power hp pd count R r l S live V law⟩

#print axioms branch_slot_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
