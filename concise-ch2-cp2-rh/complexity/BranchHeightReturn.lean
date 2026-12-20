import BranchHeightTask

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

/-- Expand all internal joins and questions to primitive
    paired height. The input width now tests both family implications,
    including schedules that previously separated the two demands. -/
theorem branch_height_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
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
    let room := fun (B : X → X → Prop) i j =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧
        ¬ ro_less Q e o k i ∧ ¬ ro_less Q e o h j
    let checkIn := fun d R m S V (B : X → X → Prop) =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ checksGiven d R m S k h V
    let solveIn := fun d R m S V (B : X → X → Prop) =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ solvesAt d R m S k h V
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
    let sameFamilies := fun t L =>
      ∀ P, (∃ B, generated L B ∧ works t P solveIn B) ↔
        ∃ C, generated L C ∧ works t P checkIn C
    let injects := fun (T : (X → X → Prop) → Prop) b =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        (∀ A, T A → level b Q (get A)) ∧
        ∀ A B, T A → T B → (equal (get A) (get B) ↔ equal A B)
    let lossless := fun d R b => ∃ Y, fits d R b Y ∧ reflects d R Y
    let width := fun t (test : X → Prop) r => rc_count Q e o r ∧
      ∀ h b, rpow_at Q e o t h b → (test b ↔ ¬ ro_less Q e o h r)
    let parentSize := fun t R n r =>
      ∃ d, rpow_at Q e o t n d ∧ width t (injects (level d R)) r
    let inputSize := fun t R n r =>
      ∃ d, rpow_at Q e o t n d ∧ width t (lossless d R) r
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
    let verdictAt := fun d R m S k h (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      ∃ Y, pathAt d R k h Y ∧ reads d R Y (fun F => finds m S (V F))
    let verdictIn := fun d R m S V (B : X → X → Prop) =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ verdictAt d R m S k h V
    let passesDecisions := fun t L =>
      ∀ P, (∃ B, generated L B ∧ works t P checkIn B) →
        ∃ C, generated L C ∧ works t P verdictIn C
    let singleQuestion := fun t (B : X → X → X → Prop) =>
      ∀ n k h, B n k h ↔ rpow_at Q e o t n k ∧ SameRow Q h e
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
    let byDepth := fun (H : X → (X → X → Prop) → X → (X → X → Prop) →
        (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) → X → Prop)
        d R m S V (B : X → X → Prop) =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧ H d R m S V k
    let coversWidth := fun t R L =>
      ∃ B, generated L B ∧ ∀ n, rc_count Q e o n → ∃ d, inputSize t R n d ∧
        ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B n k h ∧ ¬ ro_less Q e o k d
    let primitivePass := fun t L H =>
      ∀ P, (∃ B, generated L B ∧ works t P (byDepth checkedAt) B) →
        ∃ A, generated L A ∧ works t P (byDepth H) A
    let primitiveSame := fun t L =>
      ∀ P, (∃ B, generated L B ∧ works t P (byDepth answerable) B) ↔
        ∃ A, generated L A ∧ works t P (byDepth checkedAt) A
    ∃ t, IntrinsicSum Q e e t ∧
      (∀ n d, rpow_at Q e o t n d → ∀ R, SameViews Q R →
        ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V →
          (∃ i j k, triple d R m S V i j k) ∧
          branchLaw d R m S V (canGive d R m S V) ∧
          (∀ J, branchLaw d R m S V J → ∀ C, clear d R C → ∀ k, rc_count Q e o k →
            (J C k ↔ canGive d R m S V C k)) ∧
          ∀ C, clear d R C → ∃ j, height d R m S V C j ∧
            (∃ W, returnsViaPair d R j W ∧ accepted d R m S V C W) ∧
            (∀ k h W, pathAt d R k h W → accepted d R m S V C W → ¬ ro_less Q e o k j) ∧
            (SameRow Q j o ↔ unanimous d R m S V C)) ∧
      (∀ R, SameViews Q R → ∀ L,
        (primitiveSame t L ↔ coversWidth t R L) ∧
        (primitivePass t L answerable ↔ coversWidth t R L) ∧
        (primitivePass t L existsAt ↔ coversWidth t R L) ∧
        (primitiveSame t L ↔ passesDecisions t L)) ∧
      primitiveSame t (singleQuestion t) ∧ ¬ sameFamilies t (singleQuestion t) ∧
      ∀ R, SameViews Q R →
        ¬ primitiveSame t (computed (parentSize t R)) ∧ primitiveSame t (computed (inputSize t R)) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro fits derives opposite cross paired reflects clear blank named enlarge
  intro mix probe routes fresh flexible cells supplied offers pathAt serves
  intro solvesAt reads checksGiven room checkIn solveIn oneBudget combinedBudget generated works
  intro sameFamilies injects lossless width parentSize inputSize baseBudget productBudget underBudget computed
  intro verdictAt verdictIn passesDecisions singleQuestion direct viaPair returnsViaPair unanimous accepted canGive
  intro yesSide noSide height allInputs branchLaw reports threshold checkedAt answerable existsAt
  intro leastHeight triple byDepth coversWidth primitivePass primitiveSame
  obtain ⟨t,choose,two,select,each,_,_,cmp,_,_⟩ := branch_rate_return w ee back face sq miss turn
  have family := branch_height_families w ee back face sq miss turn t two each choose select
  have decide := branch_scale_decisions w ee back face sq miss turn t two each choose select
  have agree (L) := (family L).1.trans (branch_height_cover w ee t two Q (views_self Q) L).2
  obtain ⟨yes,no⟩ := branch_scale_contrast w t two
  refine ⟨t,two,?_,?_,(agree _).mpr yes,fun eq => no ((cmp _).1.mp eq),?_⟩
  · intro n d power R r a m size S s V ok
    obtain ⟨measured,laws,unique,_,rest⟩ := branch_height_task w ee back face sq miss turn
      t two each choose select n d power R r a m size S s V ok
    refine ⟨measured,laws,unique,?_⟩
    intro C clearC
    obtain ⟨j,cut,_,path,force,zero,_⟩ := rest C clearC
    exact ⟨j,cut,path,force,zero⟩
  · intro R r L
    have width := (branch_height_cover w ee t two R r L).1
    exact ⟨(family L).1.trans width,(family L).2.1.trans width,(family L).2.2.1.trans width,
      (agree L).trans (decide L).1.symm⟩
  intro R r
  obtain ⟨low,high⟩ := branch_scale_widths w ee t two R r
  exact ⟨fun eq => low ((agree _).mp eq),(agree _).mpr high⟩

#print axioms branch_height_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
