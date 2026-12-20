import BranchRateSum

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

/-- A transfer from the unit pair must already allow the
    exclusion task. At the initial level, the complete pattern itself
    can be checked within one step. -/
theorem branch_rate_first (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let exclusions := fun d R F => avoids (forbid d R F)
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
    let room := fun (B : X → X → Prop) i j =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧
        ¬ ro_less Q e o k i ∧ ¬ ro_less Q e o h j
    let checkIn := fun d R m S V (B : X → X → Prop) =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ checksGiven d R m S k h V
    let solveIn := fun d R m S V (B : X → X → Prop) =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ solvesAt d R m S k h V
    let fromOne := fun t d R B =>
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
        checksGiven d R m S e e V → solveIn d R m S V B
    let selects := fun t
        (choose : X → (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ n d, rpow_at Q e o t n d → rule d (choose n)
    let rates := fun t =>
      ∀ n, rc_count Q e o n → ∃ d p m, rpow_at Q e o t n d ∧
        rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
        ∀ R, SameViews Q R → prices n d p m R
    let accommodates := fun t (B C : X → X → X → Prop) =>
      ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
        checkIn d R m S V (B n) → solveIn d R m S V (C n)
    let oneBudget := fun (_ : X) k h => SameRow Q k e ∧ SameRow Q h e
    ∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
      ∀ B, accommodates t oneBudget B →
        (∀ n d, rpow_at Q e o t n d → fromOne t d Q (B n)) ∧
        (∀ n d p m, rpow_at Q e o t n d → rc_count Q e o p → IntrinsicSum Q p e d →
          IntrinsicSum Q d d m → prices n d p m Q → room (B n) p n) ∧
        ∀ n, rc_count Q e o n → room (B n) e e := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro derives query target forbid avoids exclusions rule blank named enlarge
  intro mix probe routes fresh flexible cells supplied offers pathAt serves
  intro solvesAt reads checksGiven retains completeAt prices room checkIn solveIn fromOne
  intro selects rates accommodates oneBudget
  intro t two each choose select B transfer
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  have start : ∀ n d, rpow_at Q e o t n d → fromOne t d Q (B n) := by
    intro n d power a m size S s V ok given
    exact transfer n d power Q (views_self Q) a m size S s V ok
      ⟨e,e,he,he,⟨am_refl,am_refl⟩,given⟩
  have first : ∀ n d p m, rpow_at Q e o t n d → rc_count Q e o p → IntrinsicSum Q p e d →
      IntrinsicSum Q d d m → prices n d p m Q → room (B n) p n := by
    intro n d p m power hp pd dd price
    exact (branch_rate_sharp w ee back face sq miss turn t n d p m two power hp pd dd
      Q (views_self Q) price choose select (B n)).1 (start n d power)
  refine ⟨start,first,?_⟩
  intro n hn
  obtain ⟨d,p,m,power,hp,pd,dd,atR⟩ := each n hn
  have price := atR Q (views_self Q)
  rcases rc_cases hn with zero|⟨i,hi,step⟩
  · have ht := an_sum_axis w am_unit am_unit two
    have de := rpow_congr w power (rpow_zero ht) am_refl zero
    obtain ⟨z,_,count,_⟩ := rpow_total w ht (rc_succ hp pd)
    obtain ⟨V,ok,check,need⟩ := branch_rate_pattern w ee back face sq miss
      t n d p m z two power hp pd count Q (views_self Q) price
    have given : checksGiven d Q z Q e e V := by
      intro A a
      obtain ⟨W,run,read⟩ := check A a
      exact ⟨W,branch_slot_pad w d e _ _ W run e e he he
        (fun lt => ro_strict w lt (am_rev de)) (fun lt => ro_strict w lt am_refl),read⟩
    obtain ⟨k,h,hk,hh,allow,run⟩ := start n d power d z count Q (views_self Q) V ok given
    have lower := need k h run
    exact ⟨k,h,hk,hh,allow,fun lt => lower.1 (ro_lt_rows w lt am_refl (am_rev de)),
      fun lt => lower.2 (ro_lt_rows w lt am_refl (am_rev de))⟩
  obtain ⟨k,h,hk,hh,allow,x,y⟩ := first n d p m power hp pd dd price
  have nz := roc_live w hi step
  have live : ¬ SameRow Q p o := by
    intro gone
    have de := am_rev ((rc_add_zero w gone).mp (an_swap w pd))
    exact nz ((rpow_faithful w two power (rpow_zero (an_sum_axis w am_unit am_unit two))).mp de)
  have pos (j l : X) (hj : rc_count Q e o j) (hl : rc_count Q e o l)
      (high : ¬ ro_less Q e o j l) (nonzero : ¬ SameRow Q l o) : ¬ ro_less Q e o j e := by
    intro lt
    rcases rc_cases hl with null|⟨a,ha,up⟩
    · exact nonzero null
    exact high (ro_lt_rows w ((roc_gap w (rc_null am_refl) hl).mpr
      ⟨l,hl,nonzero,((an_group w).reversible.toProbeSum.zero (ra_origin w) l).1⟩)
        (am_rev (branch_first w hj lt)) am_refl)
  exact ⟨k,h,hk,hh,allow,pos k p hk hp x live,pos h n hh hn y nz⟩

#print axioms branch_rate_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
