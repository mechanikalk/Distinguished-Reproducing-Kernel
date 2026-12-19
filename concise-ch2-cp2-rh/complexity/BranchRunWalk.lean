import BranchReportFork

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

/-- Follow the actual product tree. A split over two families of k
    parents uses k minus one joins for the first product, one question
    and one continuation. The report adds just the final question. -/
theorem branch_run_walk (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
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
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
    let possible := fun d R k h W =>
      ∀ S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop), (∀ U, initial d R U → S U) → runs d R k h S W
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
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
    let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
      (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
        (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
    let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
        (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
    ∀ t, IntrinsicSum Q e e t → ∀ name, tags name →
      ∀ n d R M Y H, walk t n d R M Y H →
        ∀ p, rc_count Q e o p → IntrinsicSum Q p e d →
          possible d R p n Y ∧
          ∀ j, IntrinsicSum Q n e j → possible d R d j (report name Y) := by
  intro equal move stage level stable binary derives put combines reads runs fixedAt initial
  intro possible root marks choose query walk tags report
  intro t two name tag n d R M Y H tree
  let prove := fun n d R M Y H => walk t n d R M Y H ∧
    ∀ p, rc_count Q e o p → IntrinsicSum Q p e d →
      ∀ m A, (∀ U, level d R U → level m A U) →
        possible m A p n Y ∧ ∀ j, IntrinsicSum Q n e j → possible m A d j (report name Y)
  have result : prove n d R M Y H := by
    refine tree prove ?_ ?_
    · intro i k U D io ke u mark
      refine ⟨fun _ leaf _ => leaf _ _ _ D io ke u mark,?_⟩
      intro p _ pk m A sub
      have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      have po := rc_injective w pk oe ke
      have here := sub U ((branch_leaf_row w ee k ke U u U).mpr (fun _ _ => Iff.rfl))
      refine ⟨fun S _ _ leaf _ _ => leaf p i S U po io,?_⟩
      intro j step S start
      have last := branch_run_leaf w ee back face sq miss name tag m A U here S start i j io step
      exact branch_run_row w m A e j S _ last k j (am_rev ke) am_refl
    intro i j k l U S T B C V W J L hi ij hk kk u s z diff left right
    refine ⟨fun P leaf split => split i j k l U S T B C V W J L hi ij hk kk u s z diff
      (left.1 P leaf split) (right.1 P leaf split),?_⟩
    intro p _ pl m A sub
    have cut := branch_two_halves w ee k l hk kk U S T u s z diff
    have sl (X' : X → X → Prop) (x : level k S X') :=
      sub _ ((cut X').1.mpr (.inl x))
    have sr (X' : X → X → Prop) (x : level k T X') :=
      sub _ ((cut X').1.mpr (.inr x))
    obtain ⟨q,hq,qk,build⟩ := branch_walk_joins w ee t i k S B V J left.1 m A sl
    have test := (branch_run_gate w ee back face sq miss t two i k S B V J left.1 m A sl).1
    have run := branch_run_split w m A q B build _ test
    obtain ⟨a,ka⟩ := (an_group w).reversible.toProbeSum.total k q
    have ap := rc_injective w ((rc_add_step w qk ka).mp kk) pl am_refl
    have kp := (ag_rows w am_refl am_refl ap).mp ka
    obtain ⟨lv,lr⟩ := left.2 q hq qk m A sl
    obtain ⟨rv,rr⟩ := right.2 q hq qk m A sr
    let question := fun F => query Q e e (B F)
    let D := fun F => choose (question F) (W F) (V F)
    have pick (F : (X → X → Prop) → Prop) (_ : binary m A F) :
        (question F → equal (D F) (W F)) ∧ (¬ question F → equal (D F) (V F)) := by
      have gate := branch_gate X (question F) (question F) (W F) (V F) Q Q
      exact ⟨gate.1,gate.2.1⟩
    refine ⟨run q k i j p hq qk hi ij kp W V D rv lv pick,?_⟩
    intro h jh
    have first := (branch_follow w ee i k S V J
      (branch_walk_reads w ee back face sq miss t two i k S B V J left.1)).1
    have second := (branch_follow w ee i k T W L
      (branch_walk_reads w ee back face sq miss t two i k T C W L right.1)).1
    have fork := branch_report_fork Q e o name tag m A question W V D pick
      (fun F f => sr _ (second F ⟨f.1,fun X x => f.2 X (sr X x)⟩).1)
      (fun F f => sl _ (first F ⟨f.1,fun X x => f.2 X (sl X x)⟩).1)
    obtain ⟨b,kb⟩ := (an_group w).reversible.toProbeSum.total k e
    have sum := an_swap w ((rc_add_step w kb (an_swap w kp)).mpr pl)
    exact run k b j h l hk kb (rc_succ hi ij) jh sum _ _ _ (rr j ij) (lr j ij) fork
  intro p hp pd
  exact result.2 p hp pd d R (fun _ u => u)

#print axioms branch_run_walk
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
