import BranchSpanTransfer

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

/-- The least number of final alternatives and the least depth are
    attained together. Readings in sequence and readings available
    together have different sharp tests. The comparison concerns
    information at an interface, without assigning work to evaluation. -/
theorem branch_span_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let suppliedVia := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b =>
      ∃ W : ((X → X → Prop) → Prop) → (X → X → Prop) → X → X → Prop,
        ∀ F U, binary d R F → level m S U → level b Q (W F U) ∧
          ∀ G T, binary d R G → level m S T →
            (equal (W F U) (W G T) ↔ (V F U ↔ V G T))
    let transfers := fun t d R b =>
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
        ∀ V, legal d R m S V → suppliedVia d R m S V b → via d R m S V b
    let constantAnswer := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      ∀ F U G T, binary d R F → level m S U → binary d R G → level m S T →
        (V F U ↔ V G T)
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
    let withUnit := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal Q A ∨ equal (Y F) A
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
    ∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧ rc_count Q e o e ∧
      (∀ i j, rc_count Q e o i → rc_count Q e o j → ∃ b c h a,
        rpow_at Q e o t i b ∧ rpow_at Q e o t j c ∧
        IntrinsicSum Q i j h ∧ rpow_at Q e o t h a ∧ am_mul Q e o b c a ∧
        ∃ pack left right, rectangle b c a pack left right ∧
          ∀ W, level a Q W → level c (left W) W) ∧
      ∀ n, rc_count Q e o n → ∃ d m z, rpow_at Q e o t n d ∧
        IntrinsicSum Q d d m ∧ rpow_at Q e o t d z ∧ level d Q Q ∧
        ∀ R, SameViews Q R →
          (legal d R m R (exclusions d R) ∧ suppliedVia d R m R (exclusions d R) t ∧
            minimum d R m R (exclusions d R) d ∧ interfaces t d R m R (exclusions d R) n) ∧
          (∃ Y, archive d R z Y ∧ legal d R z Q (pinned Y) ∧
            suppliedVia d R z Q (pinned Y) t ∧ minimum d R z Q (pinned Y) z ∧
            interfaces t d R z Q (pinned Y) d ∧
            ¬ after d R z Q (pinned Y) (across Y) e ∧
            after d R z Q (pinned Y) (across Y) t ∧
            after d R z Q (withUnit Y) (across Y) e) ∧
          (∀ h, rc_count Q e o h → ∃ b, rpow_at Q e o t h b ∧
            (transfers t d R b ↔ SameRow Q h o ∨ ¬ ro_less Q e o h d)) ∧
          ∀ a, rc_count Q e o a → ∃ m, rpow_at Q e o t a m ∧ ∀ S, SameViews Q S →
          (∃ A, level m S A) ∧ ∀ V, legal d R m S V →
            (∀ h b, rpow_at Q e o t h b →
              (suppliedVia d R m S V b ↔ ¬ SameRow Q h o ∨ constantAnswer d R m S V)) ∧
            ∃ l r, measured t d R m S V l r ∧
              ¬ ro_less Q e o m l ∧ ¬ ro_less Q e o z l ∧
              ¬ ro_less Q e o a r ∧ ¬ ro_less Q e o d r ∧
              ∃ T : (X → X → Prop) → Prop, (∀ A, T A → level m S A) ∧ indexed l T ∧
                ∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds indexed
  intro hitsWithin fits visible common shared via together after joint restricted perValue derives
  intro serial minimum depth interfaces measured suppliedVia transfers constantAnswer opposite
  intro cross paired across reflects outputs archive pinned withUnit query target forbid avoids
  intro exclusions rectangle
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have ht := an_sum_axis w am_unit am_unit two
  have zero : rc_count Q e o o := rc_null am_refl
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have he := rc_succ zero step
  have one := rpow_one w ht
  refine ⟨t,two,zero,he,?_,?_⟩
  · intro i j hi hj
    obtain ⟨b,_,first,_⟩ := rpow_total w ht hi
    obtain ⟨c,_,second,_⟩ := rpow_total w ht hj
    obtain ⟨h,sum⟩ := (an_group w).reversible.toProbeSum.total i j
    obtain ⟨a,_,size,_⟩ := rpow_total w ht (branch_add w hi hj sum)
    exact ⟨b,c,h,a,first,second,sum,size,branch_span_product w ee back face sq miss turn
      t i b j c h a two first second sum size⟩
  intro n hn
  obtain ⟨d,_,power,_⟩ := rpow_total w ht hn
  have hd := (branch_power_cancel w two power).1
  rcases rc_cases hd with gone|⟨p,hp,pd⟩
  · exact ((branch_positive_power w (ro_rise w (ro_unit w).1 (ro_unit w) two) power).2 gone).elim
  obtain ⟨m,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  obtain ⟨u,_,prior,_⟩ := rpow_total w ht hp
  obtain ⟨z,prod,_⟩ := am_total w ht u
  have twice := ad_right w (an_group w) two am_one_left am_one_left prod
  have count := rpow_succ prior pd prod
  have hz := (branch_power_cancel w two count).1
  refine ⟨d,m,z,power,dd,count,branch_unit_return w d hd,?_⟩
  intro R r
  obtain ⟨Y,book⟩ := branch_span_archive w ee t n d z two power count R r
  have choice := branch_span_choice w ee back face sq miss turn t n d m z two power dd count R r
  have check := (branch_fiber_examples w ee d R z (branch_unit_return w z hz) Y book.1).1
  have ok := ((branch_fiber_verify Q e o d R z Q (pinned Y) Y
    (fun F G f g => (book.2.1 F G f g).mpr)).mp check).1
  have least : minimum d R z Q (pinned Y) z :=
    ⟨hz,branch_slot_pinned w ee t d z two count R Y book⟩
  have worst := branch_span_exact w ee back face sq miss turn t n d z two power count R r
    d z count Q (views_self Q) _ ok d z count least
  have send := branch_span_supplied w ee face sq miss turn t e t two one d R
  have pos := roc_live w zero step
  refine ⟨⟨choice.1,(send _ _ _ choice.1).mpr (.inl pos),choice.2⟩,
    ⟨Y,book,ok,(send _ _ _ ok).mpr (.inl pos),least,worst,
      branch_span_loss w ee back face sq miss turn t u z two (branch_power_cancel w two prior).1
        twice d R Y book⟩,?_,?_⟩
  · intro h hh
    obtain ⟨b,_,size,_⟩ := rpow_total w ht hh
    exact ⟨b,size,branch_span_transfer w ee back face sq miss turn t n d z two power count
      R r _ ok worst h b size⟩
  intro a ha
  obtain ⟨l,_,size,_⟩ := rpow_total w ht ha
  refine ⟨l,size,?_⟩
  intro S s
  have all := branch_span_value w ee back face sq miss turn t n d z two power count R r a l size S s
  exact ⟨all.1,fun V law => ⟨fun h b p =>
    branch_span_supplied w ee face sq miss turn t h b two p d R l S V law,all.2 V law⟩⟩

#print axioms branch_span_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
