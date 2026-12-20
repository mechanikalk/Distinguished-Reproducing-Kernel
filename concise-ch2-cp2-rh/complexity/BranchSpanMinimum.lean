import BranchSpanDecision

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

/-- Every finite relation has a least number of final alternatives,
    determined up to agreement of rows. A set attaining that
    number is supplied even if the number is zero. -/
theorem branch_span_minimum (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let resolves := fun d R => ∀ C, clear d R C →
      (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
    let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ R F, SameViews Q R → binary d R F →
        level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
        ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
    let minimum := fun d R m S V l => rc_count Q e o l ∧
      ∀ b, rc_count Q e o b → (hitsWithin d R m S V b ↔ ¬ ro_less Q e o b l)
    ∀ d R, resolves d R → ∀ m S, SameViews Q S → rc_count Q e o m →
      indexed m (level m S) → resolves m S → ∀ pick, rule m pick → ∀ V, legal d R m S V →
        ∃ l, minimum d R m S V l ∧ ¬ ro_less Q e o m l ∧
          (∃ T, (∀ A, T A → level m S A) ∧ indexed l T ∧
            ∀ F, binary d R F → finds m S (V F) → ∃ A, T A ∧ V F A) ∧
          ∀ r, minimum d R m S V r → SameRow Q l r := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds indexed
  intro hitsWithin clear resolves rule minimum
  intro d R input m S s hm idx candidates pick select V ok
  have test := branch_span_decision w ee d R input m S s hm idx candidates pick select V ok
  have grow (k h : X) (hk : rc_count Q e o k) (hh : rc_count Q e o h)
      (le : ¬ ro_less Q e o h k) (hit : hitsWithin d R m S V k) : hitsWithin d R m S V h := by
    obtain ⟨T,valid,all,l,hl,kl,num⟩ := hit
    refine ⟨T,valid,all,l,hl,?_,num⟩
    intro lt
    rcases ro_total w (rc_self w hk) (rc_self w hh) with eq|low|high
    · exact kl (ro_lt_rows w lt (am_rev eq) am_refl)
    · exact kl (ro_trans w low lt)
    exact le high
  have full : hitsWithin d R m S V m :=
    ⟨level m S,fun _ a => a,fun _ _ yes => yes,m,hm,(branch_bounds w m hm).2.1.2,idx⟩
  obtain ⟨l,hl,ml,cut,unique⟩ := branch_span_least w (hitsWithin d R m S V)
    (fun k hk => (test k hk).2) grow m hm full
  refine ⟨l,⟨hl,cut⟩,ml,?_,fun r u => unique r u.1 u.2⟩
  obtain ⟨T,valid,pass,k,hk,lk,num⟩ := (cut l hl).mpr (branch_bounds w l hl).2.1.2
  have kl := (cut k hk).mp ⟨T,valid,pass,k,hk,(branch_bounds w k hk).2.1.2,num⟩
  rcases ro_total w (rc_self w hk) (rc_self w hl) with eq|low|high
  · obtain ⟨I,full,onto,faith⟩ := num
    refine ⟨T,valid,⟨I,?_,onto,?_⟩,pass⟩
    · intro i hi lt
      exact full i hi (ro_lt_rows w lt am_refl (am_rev eq))
    intro i A a
    have old := faith i A a
    exact ⟨old.1,ro_lt_rows w old.2.1 am_refl eq,old.2.2⟩
  · exact (kl low).elim
  exact (lk high).elim

#print axioms branch_span_minimum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
