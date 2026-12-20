import BranchPrefixCuts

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

/-- Supply the levels and the minimum for every eligible
    relation, and exhibit both exclusion and full input tasks.
    In each case the return comparison applies to all readings
    that attain the minimum binary depth. -/
theorem branch_prefix_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let common := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A =>
      ∀ G, binary d R G → equal (Y F) (Y G) → finds m S (V G) → V G A
    let shared := fun d R m S V Y =>
      ∀ F, binary d R F → ∃ A, level m S A ∧ common d R m S V Y F A
    let via := fun d R m S V b =>
      ∃ Y, fits d R b Y ∧ visible d R Y ∧ shared d R m S V Y
    let together := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ U, level m S U ∧ ∀ G, binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → finds m S (V G) → V G U
    let after := fun d R m S V Y c =>
      ∃ Z, fits d R c Z ∧ visible d R Z ∧ together d R m S V Y Z
    let joint := fun d R m S V b c =>
      ∃ Y, fits d R b Y ∧ visible d R Y ∧ after d R m S V Y c
    let restricted := fun (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y : (((X → X → Prop) → Prop) → X → X → Prop)) A F U =>
      equal A (Y F) ∧ V F U
    let perValue := fun d R m S V b Y c =>
      ∀ A, level b Q A → hitsWithin d R m S (restricted V Y A) c
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let serial := fun d R m S V b c =>
      ∃ Y Z, fits d R b Y ∧ visible d R Y ∧ fits d R c Z ∧
        derives d R Y Z ∧ shared d R m S V Z
    let minimum := fun d R m S V l => rc_count Q e o l ∧
      ∀ b, rc_count Q e o b → (hitsWithin d R m S V b ↔ ¬ ro_less Q e o b l)
    let depth := fun t l r => rc_count Q e o r ∧
      ∀ i b, rpow_at Q e o t i b → (¬ ro_less Q e o b l ↔ ¬ ro_less Q e o i r)
    let interfaces := fun t d R m S V r =>
      (∀ i b, rpow_at Q e o t i b →
        (via d R m S V b ↔ ¬ ro_less Q e o i r)) ∧
      ∀ i b j c, rpow_at Q e o t i b → rpow_at Q e o t j c →
        (serial d R m S V b c ↔ ¬ ro_less Q e o i r ∧ ¬ ro_less Q e o j r) ∧
        (∀ Y, fits d R b Y → visible d R Y →
          (after d R m S V Y c ↔ perValue d R m S V b Y c)) ∧
        ∀ h, IntrinsicSum Q i j h →
          (joint d R m S V b c ↔ ¬ ro_less Q e o h r) ∧
          (¬ ro_less Q e o h r ↔
            ∃ Y, fits d R b Y ∧ visible d R Y ∧ perValue d R m S V b Y c)
    let measured := fun t d R m S V l r =>
      minimum d R m S V l ∧ depth t l r ∧ interfaces t d R m S V r ∧
      (∀ k, minimum d R m S V k → SameRow Q l k) ∧
      ∀ h, depth t l h → SameRow Q r h
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
    let pinned := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal (Y F) A
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let exclusions := fun d R F => avoids (forbid d R F)
    let rectangle := fun b c a
        (pack : (X → X → Prop) → (X → X → Prop) → X → X → Prop)
        (left right : (X → X → Prop) → X → X → Prop) =>
      (∀ U V, level b Q U → level c Q V → level a Q (pack U V)) ∧
      (∀ W, level a Q W → level b Q (left W) ∧ level c Q (right W)) ∧
      ∀ U V W, level b Q U → level c Q V → level a Q W →
        (equal (pack U V) W ↔ equal U (left W) ∧ equal V (right W))
    let loss := fun t d R m S V Y j =>
      ∀ k u, rpow_at Q e o t k u →
        (after d R m S V Y u ↔ ¬ ro_less Q e o k j)
    let optimalCuts := fun t d R m S V r =>
      ∃ a, rpow_at Q e o t r a ∧ via d R m S V a ∧
        (∀ Y, fits d R a Y → visible d R Y → shared d R m S V Y →
          (after d R m S V (across Y) e ↔ SameRow Q r o) ∧
          after d R m S V (across Y) t) ∧
        ∀ i j, rc_count Q e o i → rc_count Q e o j → IntrinsicSum Q i j r →
          ∃ b c, rpow_at Q e o t i b ∧ rpow_at Q e o t j c ∧
          ∃ pack left right, rectangle b c a pack left right ∧
            (∀ W, level a Q W → level c (left W) W ∧
              ∀ U, level c U W → equal U (left W)) ∧
            ∀ Y, fits d R a Y → visible d R Y → shared d R m S V Y →
              together d R m S V (fun F => left (Y F)) (fun F => right (Y F)) ∧
              loss t d R m S V (fun F => left (Y F)) j
    ∃ t, IntrinsicSum Q e e t ∧ ∀ n, rc_count Q e o n →
      ∃ d m z, rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧ rpow_at Q e o t d z ∧
        level d Q Q ∧ ∀ R, SameViews Q R →
          (legal d R m R (exclusions d R) ∧ optimalCuts t d R m R (exclusions d R) n) ∧
          (∃ Y, archive d R z Y ∧ legal d R z Q (pinned Y) ∧
            optimalCuts t d R z Q (pinned Y) d) ∧
          ∀ a, rc_count Q e o a → ∃ u, rpow_at Q e o t a u ∧ ∀ S, SameViews Q S →
            (∃ A, level u S A) ∧ ∀ V, legal d R u S V →
              ∃ l r, measured t d R u S V l r ∧ optimalCuts t d R u S V r := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro indexed hitsWithin fits visible common shared via together after joint
  intro restricted perValue derives serial minimum depth interfaces measured opposite cross
  intro paired across reflects outputs archive pinned query target forbid avoids
  intro exclusions rectangle loss optimalCuts
  obtain ⟨t,two,_,_,_,all⟩ := branch_span_return w ee back face sq miss turn
  refine ⟨t,two,?_⟩
  intro n hn
  obtain ⟨d,m,z,nd,twice,count,unit,each⟩ := all n hn
  refine ⟨d,m,z,nd,twice,count,unit,?_⟩
  intro R r
  obtain ⟨choice,⟨Y,book,ok,_,_,full,_⟩,_,other⟩ := each R r
  have cuts := branch_prefix_cuts w ee back face sq miss turn t d R
  refine ⟨⟨choice.1,cuts m R _ n two hn choice.2.2.2⟩,
    ⟨Y,book,ok,cuts z Q _ d two (rpow_count count) full⟩,?_⟩
  intro a ha
  obtain ⟨u,size,atLevel⟩ := other a ha
  refine ⟨u,size,?_⟩
  intro S s
  obtain ⟨live,measure⟩ := atLevel S s
  refine ⟨live,?_⟩
  intro V valid
  obtain ⟨_,l,h,found,_⟩ := measure V valid
  exact ⟨l,h,found,cuts u S V h two found.2.1.1 found.2.2.1⟩

#print axioms branch_prefix_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
