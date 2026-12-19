import BranchRunSupport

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

/-- Even with reuse and different work after each answer, the path
    must meet both the support bound and the question bound. No
    construction of the attaining path enters these comparisons. -/
theorem branch_run_lower (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
      L W ∨ derives d R V W
    let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let bounded := fun d R k h L W =>
      ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a S T, rc_count Q e o i → rc_count Q e o a → P i a S (fun _ => T)) →
        (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
        (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e b →
          S M → reads d R M B → P i a S Y → P i a S Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j b S V) → P k h L W
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let checksAll := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T → ∀ U, level m R U →
          (check T U ↔ avoids (forbid d R F) U)
    let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level m R (get T) ∧
          (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
    ∀ t n d p m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      rc_count Q e o p → IntrinsicSum Q p e d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R →
        ∀ k h W, bounded d R k h (initial d R) W →
          (separates d R W → ¬ ro_less Q e o k d) ∧
          (produces d m R W → ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n ∧
            (separates d R W → ro_less Q e o n h)) ∧
          (checksAll d m R W → ¬ ro_less Q e o h d) := by
  intro equal move stage level stable binary derives put combines reads bounded fixedAt initial finds
  intro off separates query target forbid avoids checksAll produces
  intro t n d p m two power hp pd dd R r k h W path
  have hd := rc_succ hp pd
  obtain ⟨I,all,onto,_⟩ := branch_index_level w ee t n d two power R r
  obtain ⟨A,u⟩ := all p hp (roc_next w pd)
  have a := (onto A).mpr ⟨p,u⟩
  obtain ⟨hk,ask,localAt⟩ := branch_run_support w ee d R A a k h W path
  have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun a => a ee)⟩
  obtain ⟨H,test,_,read,i,hi,le,idx⟩ := localAt off zero
  have keep (F : (X → X → Prop) → Prop) (f : binary d R F)
      (empty : ∀ U, level d R U → H U → ¬ F U) : equal (W off) (W F) :=
    read F f (fun U u v => ⟨fun a => (a ee).elim,fun a => (empty U u v a).elim⟩)
  refine ⟨?_,?_,?_⟩
  · intro sep
    have full (U : X → X → Prop) (u : level d R U) : H U := by
      refine (test.2 U u).resolve_right ?_
      intro no
      have one := branch_table_test w ee d R U u
      have same := keep (equal U) one (fun V _ v eq => no ((test.1 U V eq).mpr v))
      exact sep _ one same ⟨U,u,fun _ _ => Iff.rfl⟩
    have bound := branch_size_mono w d i hd hi _ _ (branch_index_level w ee t n d two power R r) idx full
    intro lt
    rcases ro_total w (rc_self w hi) (rc_self w hk) with eq|low|high
    · exact bound (ro_lt_rows w lt (am_rev eq) am_refl)
    · exact bound (ro_trans w low lt)
    exact le high
  · intro out
    have pick := (branch_lift_output w ee back face sq miss turn d m hd dd R r W).mp out
    have cert := branch_certificate_depth w ee t n d p two power hp pd R r W pick H test keep i k hi hk idx le
    exact ⟨cert.1,branch_question_depth w ee face sq miss turn t n d two power R r h W ask pick⟩
  intro all
  obtain ⟨b,_,count,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hd
  exact (branch_check_depth w ee back face sq miss turn t n d m b two power dd count R r h W ask all).1

#print axioms branch_run_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
