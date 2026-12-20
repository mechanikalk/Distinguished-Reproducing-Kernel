import BranchHeightFamilies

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

/-- Resolve the comparison at every pair of actual
    levels. All contexts include the initial case and remain
    available after either answer. The extremal side heights
    are realized on the very same task. -/
theorem branch_height_task (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let exclusions := fun d R F => avoids (forbid d R F)
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ R F, SameViews Q R → binary d R F →
        level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
        ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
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
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → named (W F)
    let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
    let pathAt := fun d R k h Y => flexible k h (binary d R) (offers d R) Y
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
    let prices := fun n d p m R =>
      checksGiven d R m R e e (exclusions d R) ∧
      solvesAt d R m R p n (exclusions d R) ∧
      (∀ k h, solvesAt d R m R k h (exclusions d R) →
        ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n) ∧
      completeAt d R d d ∧
      ∀ k h, completeAt d R k h → ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d
    let selects := fun t
        (choose : X → (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ n d, rpow_at Q e o t n d → rule d (choose n)
    let rates := fun t =>
      ∀ n, rc_count Q e o n → ∃ d p m, rpow_at Q e o t n d ∧
        rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
        ∀ R, SameViews Q R → prices n d p m R
    let direct := fun d R k W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → P i Y → P i Z →
          (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
          P j V) → P k W
    let viaPair := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ W, cells d R W ∧ ∀ F, binary d R F →
        SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
    let returnsViaPair := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, rc_count Q e o j → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          (∀ F, binary d R F → B F ∨ ¬ B F) → viaPair d R B → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    let unanimous := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (C : (((X → X → Prop) → Prop) → Prop)) =>
      ∃ A, level m S A ∧ ∀ F, binary d R F → C F → finds m S (V F) → V F A
    let accepted := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (C : (((X → X → Prop) → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → C F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let canGive := fun d R m S V C k => ∃ W, direct d R k W ∧ accepted d R m S V C W
    let yesSide := fun (C : (((X → X → Prop) → Prop) → Prop)) (A : X → X → Prop)
        (F : (X → X → Prop) → Prop) => C F ∧ F A
    let noSide := fun (C : (((X → X → Prop) → Prop) → Prop)) (A : X → X → Prop)
        (F : (X → X → Prop) → Prop) => C F ∧ ¬ F A
    let height := fun d R m S V C j => rc_count Q e o j ∧
      ∀ k, rc_count Q e o k → (canGive d R m S V C k ↔ ¬ ro_less Q e o k j)
    let allInputs := fun (_ : (X → X → Prop) → Prop) => Q e e
    let branchLaw := fun d R m S V
        (J : ((((X → X → Prop) → Prop) → Prop) → X → Prop)) =>
      (∀ C, clear d R C → ∀ k, SameRow Q k o → (J C k ↔ unanimous d R m S V C)) ∧
      ∀ C, clear d R C → ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j →
        (J C j ↔ ∃ A, level d R A ∧ J (yesSide C A) i ∧ J (noSide C A) i)
    let reports := fun d R B k => ∃ Y, direct d R k Y ∧ reads d R Y B
    let threshold := fun (H : X → Prop) i =>
      rc_count Q e o i ∧ ∀ k, rc_count Q e o k → (H k ↔ ¬ ro_less Q e o k i)
    let checkedAt := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) k =>
      ∀ A, level m S A → reports d R (fun F => V F A) k
    let answerable := fun d R m S V => canGive d R m S V allInputs
    let existsAt := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      reports d R (fun F => finds m S (V F))
    let leastHeight := fun (H : X → Prop) d i =>
      threshold H i ∧ H i ∧ ¬ ro_less Q e o d i ∧ ∀ j, threshold H j → SameRow Q i j
    let triple := fun d R m S V i j k =>
      leastHeight (checkedAt d R m S V) d i ∧ leastHeight (existsAt d R m S V) d j ∧
      leastHeight (answerable d R m S V) d k
    ∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
      ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
        (∃ i j k, triple d R m S V i j k) ∧
        branchLaw d R m S V (canGive d R m S V) ∧
        (∀ J, branchLaw d R m S V J → ∀ C, clear d R C → ∀ k, rc_count Q e o k →
          (J C k ↔ canGive d R m S V C k)) ∧
        clear d R allInputs ∧
        ∀ C, clear d R C → ∃ j, height d R m S V C j ∧
          (∀ k, height d R m S V C k → SameRow Q j k) ∧
          (∃ W, returnsViaPair d R j W ∧ accepted d R m S V C W) ∧
          (∀ k h W, pathAt d R k h W → accepted d R m S V C W → ¬ ro_less Q e o k j) ∧
          (SameRow Q j o ↔ unanimous d R m S V C) ∧
          ∀ i, rc_count Q e o i → IntrinsicSum Q i e j →
            (∀ A, level d R A → ∃ b c, height d R m S V (yesSide C A) b ∧
              height d R m S V (noSide C A) c ∧ (¬ ro_less Q e o b i ∨ ¬ ro_less Q e o c i)) ∧
            ∃ A b c, level d R A ∧ height d R m S V (yesSide C A) b ∧
              height d R m S V (noSide C A) c ∧ ¬ ro_less Q e o i b ∧ ¬ ro_less Q e o i c ∧
                (SameRow Q b i ∨ SameRow Q c i) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro derives opposite cross paired query target forbid avoids exclusions clear
  intro rule blank named enlarge mix probe routes fresh flexible cells
  intro supplied offers pathAt serves solvesAt reads checksGiven retains completeAt prices
  intro selects rates direct viaPair returnsViaPair unanimous accepted canGive yesSide noSide
  intro height allInputs branchLaw reports threshold checkedAt answerable existsAt leastHeight triple
  intro t two each choose select n d power R r a m size S s V ok
  have hd := (branch_power_cancel w two power).1
  obtain ⟨z,_,count,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hd
  obtain ⟨Y,book⟩ := branch_span_archive w ee t n d z two power count R r
  have resolve := branch_local_resolve w ee back face sq miss turn t d z two count R Y book
  have u := ((select n d power) R (fun _ => Q e e) r ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inl ee⟩).1
  have live := ((select a m size) S (fun _ => Q e e) s ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inl ee⟩).1
  have laws := branch_height_law w d R _ u resolve m S ⟨_,live⟩ V ok
  have min := branch_height_minimum w ee back face sq miss turn t two each choose select
    n d power R r a m size S s V ok
  refine ⟨branch_height_three w ee back face sq miss turn t two each choose select
    n d power R r a m size S s V ok,laws.1,laws.2,
    ⟨fun _ _ => .inl ee,fun _ _ _ _ _ => Iff.rfl⟩,?_⟩
  intro C test
  obtain ⟨j,price,_,_,pair,bound⟩ := min C test
  refine ⟨j,price,fun k => branch_height_unique w d R m S V C j k price,pair,bound,⟨?_,?_⟩,?_⟩
  · intro zero
    exact (laws.1.1 C test j zero).mp ((price.2 j price.1).mpr (branch_bounds w j price.1).2.1.2)
  · intro one
    have no := (price.2 o (rc_null am_refl)).mp ((laws.1.1 C test o am_refl).mpr one)
    rcases rc_cases price.1 with zero|⟨p,hp,step⟩
    · exact zero
    exact (no ((roc_gap w (rc_null am_refl) price.1).mpr
      ⟨j,price.1,roc_live w hp step,((an_group w).reversible.toProbeSum.zero (ra_origin w) j).1⟩)).elim
  intro i hi step
  have sides := (branch_height_sides Q e o d R C test).1
  have balance := branch_height_balance w d R _ u m S V ok C i j hi step price
  constructor
  · intro A valid
    obtain ⟨b,left,_⟩ := min _ (sides A valid).1
    obtain ⟨c,right,_⟩ := min _ (sides A valid).2
    exact ⟨b,c,left,right,balance.1 A valid b c left right⟩
  obtain ⟨A,valid,pin⟩ := balance.2
  obtain ⟨b,left,_⟩ := min _ (sides A valid).1
  obtain ⟨c,right,_⟩ := min _ (sides A valid).2
  exact ⟨A,b,c,valid,left,right,pin b c left right⟩

#print axioms branch_height_task
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
