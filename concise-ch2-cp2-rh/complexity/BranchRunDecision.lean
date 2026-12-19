import BranchRunCheck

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

/-- A single question can determine existence, once its product has
    been formed. Every mixed path for that decision needs at least
    as many joins and questions together as there are parents. -/
theorem branch_run_decision (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let runs := fun d R k h L W =>
      ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a S T, SameRow Q i o → SameRow Q a o → P i a S (fun _ => T)) →
        (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
        (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e b →
          S M → reads d R M B → P i a S Y → P i a S Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j b S V) → P k h L W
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
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let answers := fun d R W B =>
      reads d R W B ∧ ∀ F, binary d R F →
        SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let accepts := fun d m R F => finds m R (avoids (forbid d R F))
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let walk := fun t n d R M Y H =>
      ∀ P : X → X → (X → X → Prop) →
          (((X → X → Prop) → Prop) → X → X → Prop) →
          (((X → X → Prop) → Prop) → X → X → Prop) →
          (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
        (∀ j k A D, SameRow Q j o → SameRow Q k e → SameViews Q A → marks t e D →
          P j k A (fun F => choose (F A) D Q) (fun _ => A) (fun _ _ => ¬ Q e e)) →
        (∀ i j k l A S T B C V W J L,
          rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
          SameViews Q A → root A S → root A T → ¬ equal S T →
          P i k S B V J → P i k T C W L →
          P j l A (fun F => ReadThrough Q (B F) (C F))
            (fun F => choose (query Q e e (B F)) (W F) (V F))
            (fun F U => level k S U ∨
              (query Q e e (B F) ∧ L F U) ∨ (¬ query Q e e (B F) ∧ J F U))) →
        P n d R M Y H
    ∀ t n d p m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      rc_count Q e o p → IntrinsicSum Q p e d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ M Y H, walk t n d R M Y H →
        (∃ W, runs d R d e (initial d R) W ∧ answers d R W (accepts d m R)) ∧
        ∀ k h W, bounded d R k h (initial d R) W → reads d R W (accepts d m R) →
          ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h e := by
  let off := fun _ : X → X → Prop => ¬ Q e e
  intro equal move stage level stable binary derives put combines reads runs bounded fixedAt initial
  intro opposite cross paired answers finds query target forbid avoids accepts root marks
  intro choose walk
  intro t n d p m two power hp pd dd R r M Y H tree
  have hd := rc_succ hp pd
  have law (F : (X → X → Prop) → Prop) (f : binary d R F) :
      accepts d m R F ↔ finds d R F :=
    (branch_exclusions w ee back face sq miss turn d m hd dd R r F f).2.2.2.2
  constructor
  · obtain ⟨q,_,qd,build⟩ := branch_walk_joins w ee t n d R M Y H tree d R (fun _ v => v)
    have form := branch_join_row w d R q _ M build p (rc_injective w qd pd am_refl)
    have gate := (branch_run_gate w ee back face sq miss t two n d R M Y H tree
      d R (fun _ v => v)).1
    have code := (branch_walk_product w ee t two n d R M Y H tree).2.2
    have test := branch_read_empty w ee back face sq miss t two d R M code
    have via (F : (X → X → Prop) → Prop) (f : binary d R F) :
        ¬ query Q e e (M F) ↔ accepts d m R F :=
      (test F f).2.2.trans (law F f).symm
    refine branch_run_one w ee back face sq miss d R p d hp pd M form _ ⟨?_,?_⟩
    · intro F f
      rcases gate.1 F f with miss|hit
      · exact .inr (fun pass => (via F f).mpr pass miss)
      exact .inl ((via F f).mp hit)
    intro F G f g same
    have eq := gate.2 F G f g same
    exact (via F f).symm.trans (Iff.trans
      ⟨fun no q => no (eq.mpr q),fun no q => no (eq.mp q)⟩ (via G g))
  intro k h W path read
  have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun no => no ee)⟩
  have no : ¬ accepts d m R off := by
    intro hit
    obtain ⟨_,_,bad⟩ := (law off zero).mp hit
    exact bad ee
  obtain ⟨I,all,onto,_⟩ := branch_index_level w ee t n d two power R r
  obtain ⟨A,z⟩ := all p hp (roc_next w pd)
  have a := (onto A).mpr ⟨p,z⟩
  have one := branch_table_test w ee d R A a
  have yes := (law _ one).mpr ⟨A,a,fun _ _ => Iff.rfl⟩
  have lt := branch_run_nonconstant w d R k h _ W path _ read ⟨_,one,yes⟩ ⟨_,zero,no⟩
  have lower := branch_run_lower w ee back face sq miss turn t n d p m two power hp pd dd R r k h W path
  exact ⟨lower.1 (fun F f same hit => no ((read.2 off F zero f same).mpr ((law F f).mpr hit))),lt.2⟩

#print axioms branch_run_decision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
