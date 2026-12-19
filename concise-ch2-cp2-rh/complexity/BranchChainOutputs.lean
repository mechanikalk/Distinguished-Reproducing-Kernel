import BranchLiveProduct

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

/-- Every live map satisfying the exchange comparison and detecting
    emptiness distinguishes the entire chain, including both ends. -/
theorem branch_chain_outputs (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let nested := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → F U → G U
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let chain := fun d R (Z : X → (X → X → Prop) → Prop) =>
      (∀ i, within d i → binary d R (Z i)) ∧
      (∀ U, level d R U → ¬ Z o U) ∧ (∀ U, level d R U → Z d U) ∧
      (∀ i j, within d i → within d j →
        ((sameOn d R (Z i) (Z j) ↔ SameRow Q i j) ∧
        (ro_less Q e o i j → nested d R (Z i) (Z j) ∧ ∃ A, level d R A ∧ Z j A ∧ ¬ Z i A))) ∧
      ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j → within d j →
        ∃ A, level d R A ∧ ¬ Z i A ∧
          ∀ U, level d R U → (Z j U ↔ Z i U ∨ equal A U)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
    let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → SameViews Q (W F)) ∧
      ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
        shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
    ∀ d R Z, chain d R Z → ∀ W, balanced d R W → detects d R W →
      ∀ i j, within d i → within d j → (equal (W (Z i)) (W (Z j)) ↔ SameRow Q i j) := by
  intro equal move stage level stable binary sameOn nested within chain finds off shuffle balanced detects
  intro d R Z path W law detect i j bi bj
  obtain ⟨congr,exactly⟩ := branch_nested_inputs w ee d R W law
  have pair := path.2.2.2.1
  have ij := pair i j bi bj
  have f := path.1 i bi
  have g := path.1 j bj
  refine ⟨?_,fun h => congr _ _ f g (ij.1.mpr h)⟩
  intro eq
  rcases ro_total w (rc_self w bi.1) (rc_self w bj.1) with same|lt|gt
  · exact same
  · exact ij.1.mp ((exactly.mp detect _ _ f g (ij.2 lt).1).mp eq)
  have ji := pair j i bj bi
  exact am_rev (ji.1.mp ((exactly.mp detect _ _ g f (ji.2 gt).1).mp (fun x y => (eq x y).symm)))

/-- The doubling construction attains the bound in every indexing.
    The empty input has unit output. Each new contact contributes one
    doubling, independently of all contacts that preceded it. -/
theorem branch_chain_marks (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let nested := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → F U → G U
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let chain := fun d R (Z : X → (X → X → Prop) → Prop) =>
      (∀ i, within d i → binary d R (Z i)) ∧
      (∀ U, level d R U → ¬ Z o U) ∧ (∀ U, level d R U → Z d U) ∧
      (∀ i j, within d i → within d j →
        ((sameOn d R (Z i) (Z j) ↔ SameRow Q i j) ∧
        (ro_less Q e o i j → nested d R (Z i) (Z j) ∧ ∃ A, level d R A ∧ Z j A ∧ ¬ Z i A))) ∧
      ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j → within d j →
        ∃ A, level d R A ∧ ¬ Z i A ∧
          ∀ U, level d R U → (Z j U ↔ Z i U ∨ equal A U)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
    let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → SameViews Q (W F)) ∧
      ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
        shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let codes := fun t d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F →
        (∃ i, within d i ∧ marks t i (W F)) ∧ (finds d R F ↔ ¬ W F e e)) ∧
      ∀ A, level d R A → marks t e (W (equal A))
    ∀ t d, IntrinsicSum Q e e t → rc_count Q e o d →
      ∀ R W, balanced d R W → codes t d R W →
        detects d R W ∧
        (∀ Z, chain d R Z → ∀ i, within d i → marks t i (W (Z i))) ∧
        ∀ F, binary d R F →
          (equal (W F) Q ↔ ¬ finds d R F) ∧
          (ReadThrough Q (W F) (W F) e e ↔ ¬ finds d R F) := by
  intro equal move stage level stable binary sameOn nested within chain finds off shuffle balanced detects marks codes
  intro t d two hd R W law tag
  obtain ⟨unit,⟨D,v⟩,read,pair⟩ := branch_marks w ee t two
  have test (F : (X → X → Prop) → Prop) (f : binary d R F) :
      (equal (W F) Q ↔ ¬ finds d R F) ∧
      (ReadThrough Q (W F) (W F) e e ↔ ¬ finds d R F) := by
    obtain ⟨⟨i,_,u⟩,live⟩ := tag.1 F f
    have cell : W F e e ↔ ¬ finds d R F := by
      refine ⟨fun p h => live.mp h p,?_⟩
      intro no
      rcases branch_row_cases w i o with z|ne
      · exact (read i _ u).2.2.1.mpr z
      exact (no (live.mpr (fun p => ne ((read i _ u).2.2.1.mp p)))).elim
    exact ⟨((pair i o _ _ u unit).1.trans (read i _ u).2.2.1.symm).trans cell,
      (read i _ u).2.2.2.1.trans cell⟩
  have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
  have empty : equal (W off) Q := by
    apply (test off zero).1.mpr
    rintro ⟨_,_,no⟩
    exact no ee
  refine ⟨?_,?_,test⟩
  · intro F f
    exact Iff.trans ⟨fun h x y => (h x y).symm.trans (empty x y),
      fun h x y => (empty x y).trans (h x y).symm⟩ (test F f).1
  intro Z path i b
  obtain ⟨lo,_,prev⟩ := branch_bounds w d hd
  have all : ∀ k, rc_count Q e o k → ¬ ro_less Q e o d k → marks t k (W (Z k)) := by
    intro k hk
    refine rc_induct hk (fun j => ¬ ro_less Q e o d j → marks t j (W (Z j))) ?_ ?_
    · intro j jo lim
      have bj := And.intro (branch_count_row w lo.1 (am_rev jo)) lim
      have same := (path.2.2.2.1 j o bj lo).1.mpr jo
      have no : ¬ finds d R (Z j) := by
        rintro ⟨A,a,p⟩
        exact path.2.1 A a ((same A a).mp p)
      have eQ := (test _ (path.1 j bj)).1.mpr no
      have ht := an_sum_axis w am_unit am_unit two
      exact ⟨law.1 _ (path.1 j bj),e,eQ e,rpow_null ht jo am_refl⟩
    intro j k hj ih jk lim
    have bk := And.intro (rc_succ hj jk) lim
    have bj := (prev j k hj jk bk).1
    obtain ⟨A,a,no,add⟩ := path.2.2.2.2 j k hj jk bk
    have g := tag.2 A a
    have one : equal (ReadThrough Q (W off) D) (W (equal A)) := by
      have h := branch_product_congr (Q:=Q) empty (show equal D D from fun _ _ => Iff.rfl)
      have base : equal (ReadThrough Q Q D) D := fun _ _ => views_through v.1 (fun _ => Iff.rfl)
      have eq := (pair e e _ _ v g).1.mpr am_refl
      exact fun x y => (h x y).trans ((base x y).trans (eq x y))
    have update := branch_new_factor w ee d R W law A a D ⟨v.1,one⟩
      _ _ (path.1 j bj) (path.1 k bk) no add
    exact branch_marks_move Q e o t k _ _ ((pair j e _ _ (ih bj.2) v).2.2.1 k jk) update
  exact all i b.1 b.2

#print axioms branch_chain_outputs
#print axioms branch_chain_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
