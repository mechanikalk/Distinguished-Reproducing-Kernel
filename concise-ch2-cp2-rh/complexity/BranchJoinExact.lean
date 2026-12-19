import BranchJoinSupport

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

/-- A common support, binary combination with arbitrary reuse,
    and a single product of live factors read through the opposite
    coordinates give the same capacity. Only combinations of two
    tables are counted here. -/
theorem branch_join_exact (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let supports := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        (∀ U, level d R U → H U → (F U ↔ G U)) → equal (W F) (W G)
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let covered := fun d R h W =>
      ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧ supports d R H W ∧
        ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k H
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
    ∀ t, IntrinsicSum Q e e t → ∀ d R A, level d R A → ∀ k h b, rc_count Q e o k →
      IntrinsicSum Q k e h → rpow_at Q e o t h b → ∀ W,
        (joins d R k (initial d R) W ↔ covered d R h W) ∧
        (covered d R h W ↔ carries t d R h b W) := by
  intro equal move stage level stable binary fixedAt initial derives put combines joins
  intro supports indexed covered marks small choose factors opposite cross paired across carries
  intro t two d R A a k h b hk step pow W
  have need : joins d R k (initial d R) W → covered d R h W :=
    fun path => (branch_join_support w ee d R k W path).2 h step
  have make : covered d R h W → carries t d R h b W := by
    rintro ⟨H,_,inside,keep,l,hl,le,idx⟩
    obtain ⟨D,pack,cmp⟩ := branch_index_bundle w ee d R A a h (rc_succ hk step)
      l hl le H inside idx
    obtain ⟨M,run,range,read⟩ := branch_record_bundle w ee t two d R h D pack b pow
    obtain ⟨live,go,ret⟩ := branch_mark_return w ee back face sq miss t two d R b M range
    refine ⟨M,run,range,live,go,ret,?_⟩
    intro F G f g same
    have seen := cmp F G f g (read F G f g (ret F G f g same))
    exact keep F G f g (fun U _ h => seen U h)
  have use : carries t d R h b W → joins d R k (initial d R) W := by
    rintro ⟨M,run,_,_,go,_,out⟩
    have seq := (branch_factor_count w d R h M run).2.2 k hk step
    exact branch_join_read Q e o d R k M seq W
      (fun F G f g eq => out F G f g (go F G f g eq))
  exact ⟨⟨need,fun p => use (make p)⟩,⟨make,fun p => need (use p)⟩⟩

#print axioms branch_join_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
