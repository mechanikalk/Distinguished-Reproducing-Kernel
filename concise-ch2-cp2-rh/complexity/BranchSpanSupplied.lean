import BranchSpanChoice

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

/-- A verifier that receives both arguments can communicate its
    definite answer by one common two-valued reading. This measures
    the distinctions at the interface after evaluating the test. -/
theorem branch_span_supplied (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let suppliedVia := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b =>
      ∃ W : ((X → X → Prop) → Prop) → (X → X → Prop) → X → X → Prop,
        ∀ F U, binary d R F → level m S U → level b Q (W F U) ∧
          ∀ G T, binary d R G → level m S T →
            (equal (W F U) (W G T) ↔ (V F U ↔ V G T))
    let constantAnswer := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      ∀ F U G T, binary d R F → level m S U → binary d R G → level m S T →
        (V F U ↔ V G T)
    ∀ t h b, IntrinsicSum Q e e t → rpow_at Q e o t h b →
      ∀ d R m S V, legal d R m S V →
        (suppliedVia d R m S V b ↔ ¬ SameRow Q h o ∨ constantAnswer d R m S V) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal suppliedVia
  intro constantAnswer
  intro t h b two power d R m S V ok
  have ht := an_sum_axis w am_unit am_unit two
  constructor
  · rintro ⟨W,law⟩
    rcases rc_cases (rpow_count power) with zero|⟨i,hi,step⟩
    · have be := rpow_congr w power (rpow_zero ht) am_refl zero
      have leaf := branch_leaf_row w ee b be Q (views_self Q)
      refine .inr ?_
      intro F U G T f u g v
      have y := (leaf _).mp (law F U f u).1
      have z := (leaf _).mp (law G T g v).1
      exact ((law F U f u).2 G T g v).mp (fun x y' => (y x y').symm.trans (z x y'))
    exact .inl (roc_live w hi step)
  rintro (positive|fixed)
  · rcases rc_cases (rpow_count power) with zero|⟨i,hi,step⟩
    · exact (positive zero).elim
    obtain ⟨name,up,tag⟩ := branch_report w ee face sq miss turn
    obtain ⟨k,_,prior,_⟩ := rpow_total w ht hi
    obtain ⟨l,prod,_⟩ := am_total w ht k
    have same := rpow_congr w (rpow_succ prior step prod) power am_refl am_refl
    have twice := ad_right w (an_group w) two am_one_left am_one_left
      (am_move w prod am_refl am_refl same)
    have hk := (branch_power_cancel w two prior).1
    refine ⟨fun F U => name Q (V F U),?_⟩
    intro F U f u
    have p := (ok.1 F f).2 U u
    refine ⟨(branch_root_level w k b hk twice Q _ _ (up Q (views_self Q) _ p)).mpr
      (branch_unit_return w k hk),?_⟩
    intro G T g v
    have cmp := tag Q Q (views_self Q) (views_self Q) _ _ p ((ok.1 G g).2 T v)
    exact ⟨fun eq => (cmp.mp eq).2,fun eq => cmp.mpr ⟨fun _ _ => Iff.rfl,eq⟩⟩
  have live := branch_unit_return w b (branch_power_cancel w two power).1
  exact ⟨fun _ _ => Q,fun F U f u => ⟨live,fun G T g v =>
    ⟨fun _ => fixed F U G T f u g v,fun _ _ _ => Iff.rfl⟩⟩⟩

#print axioms branch_span_supplied
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
