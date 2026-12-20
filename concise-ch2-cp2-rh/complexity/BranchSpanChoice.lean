import BranchSpanExact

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

/-- The exclusion task needs exactly one alternative per parent
    at a joint reading, regardless of how the capacity is split. -/
theorem branch_span_choice (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let exclusions := fun d R F => avoids (forbid d R F)
    ∀ t n d m z, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      IntrinsicSum Q d d m → rpow_at Q e o t d z → ∀ R, SameViews Q R →
        legal d R m R (exclusions d R) ∧ minimum d R m R (exclusions d R) d ∧
          interfaces t d R m R (exclusions d R) n := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds indexed
  intro hitsWithin fits visible common shared via together after joint restricted perValue derives
  intro serial minimum interfaces query target forbid avoids exclusions
  intro t n d m z two power dd count R r
  have hd := (branch_power_cancel w two power).1
  have law := branch_exclusions w ee back face sq miss turn d m hd dd R r
  have ok : legal d R m R (exclusions d R) := by
    constructor
    · intro F f
      have test := (law F f).2.1
      exact ⟨fun A B _ eq => test.1 A B eq,test.2⟩
    intro F G f g eq A a
    have u := ((branch_project w d m hd dd R A).mp a).2
    exact ((law F f).2.2.1 A a).trans ((eq _ u).trans ((law G g).2.2.1 A a).symm)
  have least : minimum d R m R (exclusions d R) d :=
    ⟨hd,branch_slot_minimum w ee back face sq miss turn t n d m two power dd R r⟩
  obtain ⟨j,next⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨c,prod,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) d
  have add := ad_right w (an_group w) two am_one_left am_one_left prod
  have size := rpow_succ power next (am_move w prod am_refl am_refl ((an_group w).single add dd))
  exact ⟨ok,least,branch_span_exact w ee back face sq miss turn t n d z two power count R r
    j m size R r _ ok n d power least⟩

#print axioms branch_span_choice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
