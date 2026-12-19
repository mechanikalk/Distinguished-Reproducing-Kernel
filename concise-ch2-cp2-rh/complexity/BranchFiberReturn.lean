import BranchFiberAll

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

/-- Construct the input and candidate levels independently. One
    common record gives a witness at the same two allowances. Checks
    made with the candidate already supplied need not do so. One orientation
    protects all computed records over the selected unit. -/
theorem branch_fiber_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
      (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
      ∀ A, level m S A → H A ∨ ¬ H A
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let common := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A =>
      ∀ G, binary d R G → equal (Y F) (Y G) → finds m S (V G) → V G A
    let shared := fun d R m S V Y =>
      ∀ F, binary d R F → ∃ A, level m S A ∧ common d R m S V Y F A
    let solvesAt := fun d R m S k h V =>
      ∃ W, pathAt d R k h W ∧ serves d R m S V W
    let hasCommon := fun d R m S k h V =>
      ∃ Y, pathAt d R k h Y ∧ shared d R m S V Y
    let hasRecord := fun d R m S k h b V =>
      ∃ Y, pathAt d R k h Y ∧ fits d R b Y ∧ shared d R m S V Y
    let hasReturn := fun d R m S k h c V =>
      ∃ Z, pathAt d R k h Z ∧ fits d R c Z ∧ shared d R m S V (across Z)
    let retains := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → sameOn d R F G
    let completeAt := fun d R k h =>
      ∃ Y, pathAt d R k h Y ∧ retains d R Y
    let coherent := fun get : (X → X → Prop) → X → X → Prop =>
      ∀ A B, equal A B → equal (get A) (get B)
    let recoversHit := fun d R m S V (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∃ get, coherent get ∧ serves d R m S V (fun F => get (Y F))
    let verifies := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
        ∀ F, binary d R F → ∀ T, equal (Y F) T → binary m S (check T) ∧
          ∀ A B, level m S A → equal A B → (check T A ↔ V F B)
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let checksAt := fun d R m S k h V =>
      ∃ Y, pathAt d R k h Y ∧ verifies d R m S V Y
    let checksGiven := fun d R m S k h (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      ∀ A, level m S A → ∃ Y, pathAt d R k h Y ∧ reads d R Y (fun F => V F A)
    let testRecord := fun d R m S k h c V =>
      ∃ Z, pathAt d R k h Z ∧ fits d R c Z ∧ verifies d R m S V (across Z)
    let respectsPair := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (cross (Y F)) (Y G) →
        sameOn m S (V F) (V G)
    let overlap := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (cross (Y F)) (Y G) →
        finds m S (V F) → finds m S (V G) → ∃ A, level m S A ∧ V F A ∧ V G A
    let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
    let carried := fun d R S (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → represented S (Y F)
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let exclusions := fun d R F => avoids (forbid d R F)
    let prices := fun n d p m R =>
      checksGiven d R m R e e (exclusions d R) ∧
      solvesAt d R m R p n (exclusions d R) ∧
      (∀ k h, solvesAt d R m R k h (exclusions d R) →
        ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n) ∧
      completeAt d R d d ∧
      ∀ k h, completeAt d R k h → ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
    let pinned := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal (Y F) A
    let withUnit := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal Q A ∨ equal (Y F) A
    let excluding := fun A U => ¬ equal A U
    let agrees := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → equal (Y F) (W F)
    let delivers := fun d R k h W => ∃ Y, pathAt d R k h Y ∧ agrees d R Y W
    let before := fun d R k h b W =>
      ∃ Y, pathAt d R k h Y ∧ fits d R b Y ∧ derives d R Y W
    let through := fun d R k h c W =>
      ∃ Z, pathAt d R k h Z ∧ fits d R c Z ∧ derives d R (across Z) W
    ∃ lift t, orients lift ∧ IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
      (∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
        ∀ d R k h Y, pathAt d R k h Y → fits d R b Y →
          ∃ Z, pathAt d R k h Z ∧ fits d R c Z ∧ pathAt d R k h (across Z) ∧
            (∀ F, binary d R F → equal (Z F) (lift (Y F)) ∧
              equal (cross (across Z F)) (Y F)) ∧
            ∀ F G, binary d R F → binary d R G →
              (equal (across Z F) (across Z G) ↔ equal (Y F) (Y G))) ∧
      (∀ h, rc_count Q e o h → ∃ b c, rpow_at Q e o t h b ∧ IntrinsicSum Q b b c ∧
        ∀ d R k W,
          (delivers d R k h W ↔ before d R k h b W) ∧
          (before d R k h b W ↔ through d R k h c W) ∧
          (delivers d R k h W ↔ ∃ Y, pathAt d R k h Y ∧ derives d R Y W)) ∧
      (∀ h, rc_count Q e o h → ∃ n d m, IntrinsicSum Q h e n ∧
        rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧
        ∀ R, SameViews Q R →
          checksGiven d R m R e e (exclusions d R) ∧
          (∀ k, ¬ solvesAt d R m R k h (exclusions d R)) ∧
          ∃ k, solvesAt d R m R k n (exclusions d R)) ∧
      ∀ n, rc_count Q e o n → ∃ d p m z, rpow_at Q e o t n d ∧
        rc_count Q e o p ∧ IntrinsicSum Q p e d ∧ IntrinsicSum Q d d m ∧
        rpow_at Q e o t d z ∧ level d Q Q ∧
        ∀ R, SameViews Q R → prices n d p m R ∧
          (legal d R m R (exclusions d R) ∧
            checksAt d R m R d d (exclusions d R) ∧
            (∀ k h, checksAt d R m R k h (exclusions d R) →
              ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
            (ro_less Q e o e n → checksGiven d R m R e e (exclusions d R) ∧
              ¬ solvesAt d R m R e e (exclusions d R))) ∧
          (ro_less Q e o e n →
            (∃ A, level d R A) ∧
            (∀ A, level d R A → binary d R (excluding A) ∧ finds d R (excluding A)) ∧
            (∀ A B, level d R A → level d R B →
              (sameOn d R (excluding A) (excluding B) ↔ equal A B)) ∧
            (∀ A B, level d R A → level d R B →
              ∃ U, level d R U ∧ excluding A U ∧ excluding B U) ∧
            (∀ A U, level d R A → level d R U →
              ((∀ B, level d R B → ¬ equal A B → excluding B U) ↔ equal A U)) ∧
            ¬ (∃ U, level d R U ∧ ∀ A, level d R A → excluding A U)) ∧
          (∃ Y, pathAt d R d d Y ∧ archive d R z Y ∧
            (∃ F G, binary d R F ∧ binary d R G ∧ equal (Y F) Q ∧
              equal (Y G) (cross Q) ∧ equal (across Y F) (across Y G) ∧ ¬ equal (Y F) (Y G)) ∧
            verifies d R z Q (pinned Y) Y ∧ verifies d R z Q (withUnit Y) Y ∧
            ¬ recoversHit d R z Q (pinned Y) (across Y) ∧
            recoversHit d R z Q (withUnit Y) (across Y) ∧
            ¬ verifies d R z Q (withUnit Y) (across Y) ∧
            solvesAt d R z Q d d (pinned Y) ∧
            ∀ k h, solvesAt d R z Q k h (pinned Y) → ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
          ∀ a, rc_count Q e o a → ∃ m, rpow_at Q e o t a m ∧ level m Q Q ∧
            ∀ S, SameViews Q S →
              (∀ V,
                (legal d R m S V ↔ ∃ k h, checksAt d R m S k h V) ∧
                (legal d R m S V ↔ checksAt d R m S d d V) ∧
                (legal d R m S V → solvesAt d R m S d d V)) ∧
              (∀ k h V Y, pathAt d R k h Y → verifies d R m S V Y →
                  ∃ get, coherent get ∧ pathAt d R k h (fun F => get (Y F)) ∧
                    serves d R m S V (fun F => get (Y F))) ∧
              (∀ V, legal d R m S V → ∀ Y, visible d R Y →
                ∀ k P, indexed k P → carried d R P Y →
                  (recoversHit d R m S V Y ↔ shared d R m S V Y)) ∧
              ∀ h, rc_count Q e o h → ∃ b c, rpow_at Q e o t h b ∧ IntrinsicSum Q b b c ∧
                (∀ k V,
                  (checksAt d R m S k h V ↔ testRecord d R m S k h c V) ∧
                  (checksAt d R m S k h V → solvesAt d R m S k h V ∧ checksGiven d R m S k h V)) ∧
                (∀ k V, legal d R m S V →
                  (solvesAt d R m S k h V ↔ hasCommon d R m S k h V) ∧
                  (hasCommon d R m S k h V ↔ hasRecord d R m S k h b V) ∧
                  (hasRecord d R m S k h b V ↔ hasReturn d R m S k h c V)) ∧
                ∀ T V Y, visible d R Y → (∀ F, binary d R F → level c T (Y F)) →
                  verifies d R m S V Y →
                  (verifies d R m S V (across Y) ↔ respectsPair d R m S V Y) ∧
                  (recoversHit d R m S V (across Y) ↔ overlap d R m S V Y) := by
  intro equal move stage level stable binary derives cells blank named supplied offers enlarge mix
  intro probe routes fresh flexible pathAt fits root orients opposite cross paired across sameOn
  intro finds admissibleAnswers visible legal serves common shared solvesAt hasCommon hasRecord hasReturn
  intro retains completeAt coherent recoversHit verifies reads checksAt checksGiven testRecord
  intro respectsPair overlap represented carried indexed query target forbid avoids exclusions
  intro prices reflects outputs archive pinned withUnit excluding agrees delivers before through
  obtain ⟨lift,up⟩ := branch_orientation w ee face turn
  obtain ⟨t,two,zero,all⟩ := branch_fiber_rates w ee back face sq miss turn
  have ht := an_sum_axis w am_unit am_unit two
  refine ⟨lift,t,up,two,zero,branch_fiber_protect w ee back face sq miss lift up,?_,?_,?_⟩
  · intro h hh
    obtain ⟨b,_,size,_⟩ := rpow_total w ht hh
    obtain ⟨c,bb⟩ := (an_group w).reversible.toProbeSum.total b b
    exact ⟨b,c,size,bb,branch_fiber_exact w ee back face sq miss turn lift up t h b c
      two size bb⟩
  · intro h hh
    obtain ⟨n,step⟩ := (an_group w).reversible.toProbeSum.total h e
    obtain ⟨d,p,m,power,_,_,dd,each⟩ := all n (rc_succ hh step)
    refine ⟨n,d,m,step,power,dd,?_⟩
    intro R r
    have price := each R r
    exact ⟨price.1,fun k ok => (price.2.2.1 k h ok).2 (roc_next w step),p,price.2.1⟩
  intro n hn
  obtain ⟨d,p,m,power,hp,pd,dd,each⟩ := all n hn
  have hd := rc_succ hp pd
  obtain ⟨u,_,prior,_⟩ := rpow_total w ht hp
  obtain ⟨z,prod,_⟩ := am_total w ht u
  have uu := ad_right w (an_group w) two am_one_left am_one_left prod
  have count := rpow_succ prior pd prod
  refine ⟨d,p,m,z,power,hp,pd,dd,count,branch_unit_return w d hd,?_⟩
  intro R r
  have price := each R r
  have complete := price.2.2.2.1
  obtain ⟨M,book⟩ := branch_local_archive w ee back face sq miss turn t n d z two power count R r
  have resolve := branch_local_resolve w ee back face sq miss turn t d z two count R M book
  obtain ⟨Y,path,archiveY⟩ := branch_fiber_book Q e o d R complete z M book
  have collide := branch_fiber_collision w ee back face sq miss u z
    (branch_power_cancel w two prior).1 (branch_power_cancel w two count).1 uu d R Y archiveY
  have priceY := branch_fiber_sharp Q e o d R price.2.2.2.2 z Y path archiveY
  refine ⟨price,branch_fiber_separation w ee back face sq miss turn n d p m hd dd R r price,
    ?_,⟨Y,path,archiveY,collide.1,collide.2.1,collide.2.2.1,collide.2.2.2.1,collide.2.2.2.2.1,
      collide.2.2.2.2.2,priceY⟩,
    branch_fiber_all w ee back face sq miss turn lift up t two d R resolve complete⟩
  intro lt
  have td := (branch_depth_order w t e t n d two (rpow_one w ht) power).mp lt
  exact branch_overlap_example w ee t n d two power td R r

#print axioms branch_fiber_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
