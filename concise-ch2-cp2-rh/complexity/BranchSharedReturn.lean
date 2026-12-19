import BranchAfterPair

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

/-- The same family attains the bounds for simultaneous layers
    and binary combinations with reuse. Pairing the witness report
    drops one answer and still supplies a witness. -/
theorem branch_shared_return (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
      L W ∨ derives d R V W
    let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let joins := fun d R k L W =>
      ∀ P : X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V, SameRow Q i o → S V → P i S V) →
        (∀ i j (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → combines d R Y Z V → P i (put d R S V) U → P j S U) →
        P k L W
    let layers := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i Y, SameRow Q i o → initial d R Y → P i Y) →
        (∀ i j Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          combines d R Y Z V → P i Y → P i Z → P j V) → P h W
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let small := fun t d R b (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let factors := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun _ => Q)) →
        (∀ i j A U Y, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → SameViews Q U → P i Y →
          P j (fun F => ReadThrough Q (Y F) (choose (F A) U Q))) → P h W
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let carries := fun t d R h b W =>
      ∃ M, factors d R h M ∧ small t d R b M ∧
        (∀ F, binary d R F → SameViews Q (M F) ∧ SameViews Q (across M F) ∧
          equal (cross (across M F)) (ReadThrough Q (M F) (M F))) ∧
        derives d R M (across M) ∧ derives d R (across M) M ∧ derives d R (across M) W
    let afterPair := fun t n d p b R W =>
      layers d R n W ∧
      ((SameRow Q p o ∨ SameRow Q p e) → layers d R o W ∧ joins d R o (initial d R) W) ∧
      ∀ k, rc_count Q e o k → IntrinsicSum Q k e p →
        joins d R k (initial d R) W ∧ carries t d R p b W
    let tracks := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let separates := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → equal (W off) (W F) → ¬ finds d R F
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let forbid := fun d R (F : (X → X → Prop) → Prop) j =>
      level d R (target Q e j) ∧ ¬ F (target Q e j)
    let produces := fun d m R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level m R (get T) ∧
          (finds m R (avoids (forbid d R F)) → avoids (forbid d R F) (get T))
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
    let bounds := fun n d m p R =>
      ∀ W,
        (∀ k, joins d R k (initial d R) W → ∀ h, IntrinsicSum Q k e h →
          (produces d m R W → ¬ ro_less Q e o h p) ∧
          (separates d R W → ¬ ro_less Q e o h d)) ∧
        (∀ i, layers d R i W →
          (produces d m R W → ro_less Q e o i n → SameRow Q p e ∧ SameRow Q i o) ∧
          (separates d R W → ¬ ro_less Q e o i n))
    let emptyOn := fun k S (B : ((X → X → Prop) → Prop) → Prop) =>
      ∀ F, binary k S F → (B F ∨ ¬ B F) ∧
        (B F ↔ ¬ finds k S F) ∧ (¬ B F ↔ finds k S F)
    ∃ t, IntrinsicSum Q e e t ∧ rc_count Q e o o ∧
      ∀ n, rc_count Q e o n → ∃ d m p b c,
        rpow_at Q e o t n d ∧ IntrinsicSum Q d d m ∧
        rc_count Q e o p ∧ IntrinsicSum Q p e d ∧
        rpow_at Q e o t p b ∧ rpow_at Q e o t d c ∧ level d Q Q ∧
        ∀ R, SameViews Q R → bounds n d m p R ∧
          (∃ M Y H, walk t n d R M Y H ∧ layers d R n M ∧ joins d R p (initial d R) M ∧
            emptyOn d R (fun F => query Q e e (M F)) ∧ separates d R M) ∧
          (∃ A, level d R A) ∧
          ∀ A, level d R A → ∃ W,
            produces d m R W ∧ detects d R W ∧ layers d R n W ∧
            joins d R p (initial d R) W ∧ carries t d R d c W ∧
            tracks d R (fun U => ¬ equal A U) (across W) ∧
            produces d m R (across W) ∧ equal (across W off) (across W (equal A)) ∧
            ¬ separates d R (across W) ∧ afterPair t n d p b R (across W) := by
  intro equal move stage level stable binary fixedAt initial derives put combines joins layers
  intro marks small choose factors opposite cross paired across carries afterPair tracks root
  intro finds off separates detects query target avoids forbid produces walk bounds emptyOn
  obtain ⟨t,two,zero,recover⟩ := branch_witness_return w ee back face sq miss turn
  refine ⟨t,two,zero,?_⟩
  intro n hn
  obtain ⟨d,m,p,b,power,dd,hp,pd,count,unit,law⟩ := recover n hn
  have hd := rc_succ hp pd
  obtain ⟨c,_,full,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hd
  refine ⟨d,m,p,b,c,power,dd,hp,pd,count,full,unit,?_⟩
  intro R r
  obtain ⟨M,Y,H,tree⟩ := branch_walk w ee face sq miss turn t n d two power R r
  have cap := branch_full_capacity w ee t n d p two power hp pd R M Y H tree
  have path := branch_walk_layers w ee t n d R M Y H tree
  have code := (branch_walk_product w ee t two n d R M Y H tree).2.2
  have read := branch_read_empty w ee back face sq miss t two d R M code
  have reject : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
  have sep : separates d R M := by
    have neg : ¬ finds d R off := by
      rintro ⟨_,_,h⟩
      exact h ee
    have yes := (read off reject).2.1.mpr neg
    intro F f same
    have refl : equal Q Q := fun _ _ => Iff.rfl
    have resp := branch_product_congr (Q:=Q) same (branch_product_congr (Q:=Q) refl same) e e
    exact (read F f).2.1.mp (resp.mp yes)
  refine ⟨branch_join_lower w ee back face sq miss turn t n d p m two power hp pd dd R r,
    ⟨M,Y,H,tree,path,(cap M).2.mp path,read,sep⟩,?_,?_⟩
  · obtain ⟨I,onto,all,_⟩ := branch_index_level w ee t n d two power R r
    obtain ⟨A,a⟩ := onto p hp (roc_next w pd)
    exact ⟨A,(all A).mpr ⟨p,a⟩⟩
  intro A a
  obtain ⟨W,_,reflect,detect,pick,track,_,after,same,_⟩ := (law R r).2 A a
  have height := (cap W).1.mp (fun F G f g test =>
    (reflect F G f g).mpr (fun U u => test U u u))
  have seq := (cap W).2.mp height
  have exactness := branch_join_exact w ee back face sq miss t two d R A a p d c hp pd full W
  refine ⟨W,pick,detect,height,seq,exactness.2.mp (exactness.1.mp seq),track,after,same,?_,
    branch_after_pair w ee back face sq miss t n d p b two power hp pd count R M Y H tree
      A a _ track⟩
  exact fun no => no _ (branch_table_test w ee d R A a) same ⟨A,a,fun _ _ => Iff.rfl⟩

#print axioms branch_shared_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
