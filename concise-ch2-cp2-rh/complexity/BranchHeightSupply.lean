import BranchHeightCover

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

/-- A single schedule covering the input depth of the
    full pattern supplies all three kinds of primitive return for
    every family, with no need to retain the previous route. -/
theorem branch_height_supply (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let selects := fun t
        (choose : X → (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ n d, rpow_at Q e o t n d → rule d (choose n)
    let rates := fun t =>
      ∀ n, rc_count Q e o n → ∃ d p m, rpow_at Q e o t n d ∧
        rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
        ∀ R, SameViews Q R → prices n d p m R
    let works := fun t (P : X → X → (X → X → Prop) → X → X → (X → X → Prop) →
        (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → Prop)
        (test : X → (X → X → Prop) → X → (X → X → Prop) →
        (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → (X → X → Prop) → Prop)
        (B : X → X → X → Prop) =>
      ∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
        P n d R a m S V → test d R m S V (B n)
    let direct := fun d R k W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → P i Y → P i Z →
          (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
          P j V) → P k W
    let accepted := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (C : (((X → X → Prop) → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → C F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let canGive := fun d R m S V C k => ∃ W, direct d R k W ∧ accepted d R m S V C W
    let allInputs := fun (_ : (X → X → Prop) → Prop) => Q e e
    let reports := fun d R B k => ∃ Y, direct d R k Y ∧ reads d R Y B
    let checkedAt := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) k =>
      ∀ A, level m S A → reports d R (fun F => V F A) k
    let answerable := fun d R m S V => canGive d R m S V allInputs
    let existsAt := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      reports d R (fun F => finds m S (V F))
    let byDepth := fun (H : X → (X → X → Prop) → X → (X → X → Prop) →
        (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → X → Prop)
        d R m S V (B : X → X → Prop) =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ H d R m S V k
    let coversDepth := fun t (B : X → X → X → Prop) =>
      ∀ n d, rpow_at Q e o t n d →
        ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B n k h ∧ ¬ ro_less Q e o k d
    ∀ t, IntrinsicSum Q e e t → rates t → ∀ choose, selects t choose →
      ∀ B, coversDepth t B → ∀ P,
        works t P (byDepth checkedAt) B ∧ works t P (byDepth existsAt) B ∧
        works t P (byDepth answerable) B := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro derives query target forbid avoids exclusions rule blank named enlarge
  intro mix probe routes fresh flexible cells supplied offers pathAt serves
  intro solvesAt reads checksGiven retains completeAt prices selects rates works direct
  intro accepted canGive allInputs reports checkedAt answerable existsAt byDepth coversDepth
  intro t two each choose select B full P
  have all := branch_height_three w ee back face sq miss turn t two each choose select
  have reach (H : X → Prop) (d i : X) (cut : (rc_count Q e o i ∧ ∀ k, rc_count Q e o k → (H k ↔ ¬ ro_less Q e o k i)) ∧
        H i ∧ ¬ ro_less Q e o d i ∧ ∀ j, (rc_count Q e o j ∧ ∀ k, rc_count Q e o k →
          (H k ↔ ¬ ro_less Q e o k j)) → SameRow Q i j)
      (hd : rc_count Q e o d) (k : X) (hk : rc_count Q e o k) (le : ¬ ro_less Q e o k d) : H k :=
    (cut.1.2 k hk).mpr (branch_scale_widen w i d k ⟨cut.1.1,cut.2.2.1⟩ hd le).2
  refine ⟨?_,?_,?_⟩
  · intro n d power R r a m size S s V ok _
    obtain ⟨k,h,hk,hh,b,le⟩ := full n d power
    obtain ⟨i,_,_,cut,_⟩ := all n d power R r a m size S s V ok
    exact ⟨k,h,hk,hh,b,reach _ d i cut (branch_power_cancel w two power).1 k hk le⟩
  · intro n d power R r a m size S s V ok _
    obtain ⟨k,h,hk,hh,b,le⟩ := full n d power
    obtain ⟨_,i,_,_,cut,_⟩ := all n d power R r a m size S s V ok
    exact ⟨k,h,hk,hh,b,reach _ d i cut (branch_power_cancel w two power).1 k hk le⟩
  intro n d power R r a m size S s V ok _
  obtain ⟨k,h,hk,hh,b,le⟩ := full n d power
  obtain ⟨_,_,i,_,_,cut⟩ := all n d power R r a m size S s V ok
  exact ⟨k,h,hk,hh,b,reach _ d i cut (branch_power_cancel w two power).1 k hk le⟩

#print axioms branch_height_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
