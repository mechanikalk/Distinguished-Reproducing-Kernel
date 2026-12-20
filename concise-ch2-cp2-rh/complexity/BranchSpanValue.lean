import BranchSpanArchive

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

/-- Obtain the least number of alternatives and the corresponding
    least full depth for the same relation. Both counts are bounded
    by the available candidates and by the complete input patterns. -/
theorem branch_span_value (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    ∀ t n d z, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d z →
      ∀ R, SameViews Q R → ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S →
        (∃ A, level m S A) ∧ ∀ V, legal d R m S V →
          ∃ l r, measured t d R m S V l r ∧
            ¬ ro_less Q e o m l ∧ ¬ ro_less Q e o z l ∧
            ¬ ro_less Q e o a r ∧ ¬ ro_less Q e o d r ∧
            ∃ T : (X → X → Prop) → Prop, (∀ A, T A → level m S A) ∧ indexed l T ∧
              ∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds indexed
  intro hitsWithin fits visible common shared via together after joint restricted perValue derives
  intro serial minimum depth interfaces measured
  intro t n d z two power count R r a m size S s
  have hm := (branch_power_cancel w two size).1
  obtain ⟨M,book⟩ := branch_span_archive w ee t n d z two power count R r
  have input := branch_local_resolve w ee back face sq miss turn t d z two count R M book
  obtain ⟨p,_,more,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hm
  obtain ⟨N,out⟩ := branch_span_archive w ee t a m p two size more S s
  have candidates := branch_local_resolve w ee back face sq miss turn t m p two more S N out
  have idx := branch_index_level w ee t a m two size S s
  obtain ⟨pick,select⟩ := branch_uniform_choice w ee back face sq miss turn t a m two size
  have live : ∃ A, level m S A := by
    have off : binary m S (fun _ => ¬ Q e e) :=
      ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun no => no ee)⟩
    exact ⟨_,(select S _ s off).1⟩
  refine ⟨live,?_⟩
  intro V ok
  obtain ⟨l,least,ml,attain,unique⟩ := branch_span_minimum w ee d R input m S s hm idx
    candidates pick select V ok
  have full : via d R m S V z := by
    refine ⟨M,book.1,fun F G f g => (book.2.1 F G f g).mpr,?_⟩
    intro F f
    have law := branch_fiber_restrict Q e o d R m S V
    have chosen := select S _ s ((law.1.mp ok).1 F f)
    refine ⟨_,chosen.1,?_⟩
    intro G g same yes
    have compare := ok.2 F G f g ((book.2.1 F G f g).mp same)
    have hit : finds m S (V F) := by
      obtain ⟨A,u,good⟩ := yes
      exact ⟨A,u,(compare A u).mpr good⟩
    exact (compare _ chosen.1).mp (chosen.2.1.mpr ((law.2.1 F).mp hit)).2
  have fit := (branch_span_capacity w ee back face sq miss turn d R input m S s live pick select
    V ok t d z two count).mpr full
  have large := (least.2 z (branch_power_cancel w two count).1).mp fit
  obtain ⟨u,scale,du,one⟩ := branch_span_depth w t l d z two least.1 count large
  have jointLaw := branch_span_interfaces w ee back face sq miss turn d R input m S s live
    pick select V ok t l u two least scale
  exact ⟨l,u,⟨least,scale,jointLaw,unique,one⟩,ml,large,(scale.2 a m size).mp ml,du,attain⟩

#print axioms branch_span_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
