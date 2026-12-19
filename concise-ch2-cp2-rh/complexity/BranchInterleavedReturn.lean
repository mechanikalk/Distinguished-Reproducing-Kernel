import BranchRunAll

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

/-- Interleave arbitrary combinations with questions about available
    tables. For the same simultaneous prohibitions recover both
    counts together for a given check, the decision, a witness,
    a joint report and all later checks. -/
theorem branch_interleaved_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let answers := fun d R W B =>
      reads d R W B ∧ ∀ F, binary d R F →
        SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
    let accepts := fun d m R F => finds m R (avoids (forbid d R F))
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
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
    let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
      (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
        (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
    let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
        (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
    ∃ t name, IntrinsicSum Q e e t ∧ tags name ∧ rc_count Q e o o ∧
      ∀ n, rc_count Q e o n → ∃ d p m j,
        rpow_at Q e o t n d ∧ rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
        IntrinsicSum Q d d m ∧ IntrinsicSum Q n e j ∧ level d Q Q ∧
        ∀ R, SameViews Q R →
          (∀ U, level m R U →
            (∃ W, runs d R e e (initial d R) W ∧
              answers d R W (fun F => avoids (forbid d R F) U)) ∧
            ∀ k h W, bounded d R k h (initial d R) W →
              reads d R W (fun F => avoids (forbid d R F) U) →
              ¬ ro_less Q e o k e ∧ ¬ ro_less Q e o h e) ∧
          (∀ k h W, bounded d R k h (initial d R) W →
            (separates d R W → ¬ ro_less Q e o k d) ∧
            (produces d m R W → ¬ ro_less Q e o k p ∧ ¬ ro_less Q e o h n ∧
              (separates d R W → ro_less Q e o n h)) ∧
            (checksAll d m R W → ¬ ro_less Q e o h d)) ∧
          ((∃ W, runs d R d e (initial d R) W ∧ answers d R W (accepts d m R)) ∧
          ∀ k h W, bounded d R k h (initial d R) W → reads d R W (accepts d m R) →
            ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h e) ∧
          ((∃ W, runs d R d d (initial d R) W ∧ checksAll d m R W ∧ produces d m R W) ∧
          ∀ k h W, bounded d R k h (initial d R) W → checksAll d m R W →
            ¬ ro_less Q e o k d ∧ ¬ ro_less Q e o h d) ∧
          ∃ M Y H, walk t n d R M Y H ∧
            runs d R p n (initial d R) Y ∧ produces d m R Y ∧ ¬ separates d R Y ∧
            runs d R d j (initial d R) (report name Y) ∧
            produces d m R (report name Y) ∧ detects d R (report name Y) ∧
            separates d R (report name Y) ∧
            ∀ F, binary d R F → level m R (report name Y F) ∧
              equal (cross (paired (report name Y F))) (Y F) ∧
              (avoids (forbid d R F) (report name Y F) ↔ accepts d m R F) := by
  intro equal move stage level stable binary derives put combines reads runs bounded fixedAt initial finds
  intro off separates query target forbid avoids checksAll produces opposite cross paired answers
  intro accepts detects root marks choose walk tags report
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have ht := an_sum_axis w am_unit am_unit two
  obtain ⟨name,up,read⟩ := branch_report w ee face sq miss turn
  have tag : tags name := ⟨up,read⟩
  refine ⟨t,name,two,tag,rc_null am_refl,?_⟩
  intro n hn
  obtain ⟨d,_,power,_⟩ := rpow_total w ht hn
  have hd := (branch_power_cancel w two power).1
  rcases rc_cases hd with zero|⟨p,hp,pd⟩
  · exact ((branch_positive_power w (ro_rise w (ro_unit w).1 (ro_unit w) two) power).2 zero).elim
  obtain ⟨m,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  obtain ⟨j,next⟩ := (an_group w).reversible.toProbeSum.total n e
  refine ⟨d,p,m,j,power,hp,pd,dd,next,branch_unit_return w d hd,?_⟩
  intro R r
  obtain ⟨M,Y,H,tree⟩ := branch_walk w ee face sq miss turn t n d two power R r
  have pick := branch_follow w ee n d R Y H
    (branch_walk_reads w ee back face sq miss t two n d R M Y H tree)
  obtain ⟨first,last⟩ := branch_run_walk w ee back face sq miss t two name tag n d R M Y H tree p hp pd
  obtain ⟨sel,joint,_,blind,_,ok⟩ := branch_report_return w ee back face sq miss turn
    d m hd dd R r name tag Y pick
  obtain ⟨l,dl⟩ := (an_group w).reversible.toProbeSum.total d e
  have test := (branch_report_size w ee d l hd dl R
    (branch_index_level w ee t n d two power R r) name tag Y pick).2.1
  have transfer := branch_lift_output w ee back face sq miss turn d m hd dd R r
  refine ⟨branch_run_check w ee back face sq miss turn d m hd dd R r,
    branch_run_lower w ee back face sq miss turn t n d p m two power hp pd dd R r,
    branch_run_decision w ee back face sq miss turn t n d p m two power hp pd dd R r M Y H tree,
    branch_run_all w ee back face sq miss turn t n d p m two power hp pd dd R r,
    M,Y,H,tree,first _ (fun _ u => u),(transfer _).mpr sel,blind,
    last j next _ (fun _ u => u),(transfer _).mpr joint,test,fun F f => (test F f).mp,?_⟩
  intro F f
  exact ⟨(ok F f).1,(ok F f).2.2⟩

#print axioms branch_interleaved_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
