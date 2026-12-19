import BranchIndexBundle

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

/-- Each half records all its answers in one table. Together those
    tables determine any output supported by the parent. The walk
    supplies both the count of each half and its depth. -/
theorem branch_full_layers (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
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
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
    let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let layers := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i Y, SameRow Q i o → initial d R Y → P i Y) →
        (∀ i j Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          combines d R Y Z V → P i Y → P i Z → P j V) → P h W
    let supports := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        (∀ U, level d R U → H U → (F U ↔ G U)) → equal (W F) (W G)
    ∀ t, IntrinsicSum Q e e t → ∀ n d R M Y H, walk t n d R M Y H →
      ∀ W, supports d R (level d R) W → layers d R n W := by
  intro equal move stage level stable binary root marks choose query walk fixedAt initial combines layers supports
  intro t two n d R M Y H tree
  have ht := an_sum_axis w am_unit am_unit two
  let claim := fun i k A => rpow_at Q e o t i k ∧
    ∀ d' R', (∀ U, level k A U → level d' R' U) →
      ∀ W, supports d' R' (level k A) W → layers d' R' i W
  have all : claim n d R := by
    refine tree (fun i k A _ _ _ => claim i k A) ?_ ?_
    · intro j k A _ zero ke a _
      refine ⟨rpow_null ht zero ke,?_⟩
      intro d' R' inside W read P leaf _
      have one := branch_leaf_row w ee k ke A a
      have here := (one A).mpr (fun _ _ => Iff.rfl)
      refine leaf j W zero ⟨A,inside A here,?_⟩
      intro F G f g same
      apply read F G f g
      intro U _ u
      have eq := (one U).mp u
      exact (f.1 A U eq).symm.trans (same.trans (g.1 A U eq))
    intro i j k l A S T _ _ _ _ _ _ hi step hk kk a s t' apart left right
    obtain ⟨x,prod,_⟩ := am_total w ht k
    have add := ad_right w (an_group w) two am_one_left am_one_left prod
    refine ⟨rpow_succ left.1 step (am_move w prod am_refl am_refl ((an_group w).single add kk)),?_⟩
    intro d' R' inside W read P leaf join
    have split := branch_two_halves w ee k l hk kk A S T a s t' apart
    have first (U : X → X → Prop) (u : level k S U) :=
      inside U ((split U).1.mpr (.inl u))
    have second (U : X → X → Prop) (u : level k T U) :=
      inside U ((split U).1.mpr (.inr u))
    obtain ⟨b,_,kb,_⟩ := rpow_total w ht hk
    have pack (B : X → X → Prop) (v : SameViews Q B)
        (sub : ∀ U, level k B U → level d' R' U) :
        ∃ Z, supports d' R' (level k B) Z ∧
          ∀ F G, binary d' R' F → binary d' R' G → equal (Z F) (Z G) →
            ∀ U, level k B U → (F U ↔ G U) := by
      obtain ⟨Z,_,_,cmp⟩ := branch_all_answers w ee t i k two left.1 b kb B v
      have restrict (F : (X → X → Prop) → Prop) (f : binary d' R' F) : binary k B F :=
        ⟨f.1,fun U u => f.2 U (sub U u)⟩
      refine ⟨Z,?_,?_⟩
      · intro F G f g same
        exact (cmp F G (restrict F f) (restrict G g)).mpr (fun U u => same U (sub U u) u)
      exact fun F G f g => (cmp F G (restrict F f) (restrict G g)).mp
    obtain ⟨B,bRead,bTest⟩ := pack S s.1 first
    obtain ⟨C,cRead,cTest⟩ := pack T t'.1 second
    refine join i j B C W hi step ?_
      (left.2 d' R' first B bRead P leaf join) (right.2 d' R' second C cRead P leaf join)
    intro F G f g eqB eqC
    apply read F G f g
    intro U _ u
    rcases (split U).1.mp u with h|h
    · exact bTest F G f g eqB U h
    exact cTest F G f g eqC U h
  exact all.2 d R (fun _ u => u)

#print axioms branch_full_layers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
