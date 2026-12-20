import BranchResidualRoutes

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

/-- The least additional depth is unique up to row
    agreement. It vanishes exactly when the given reading alone
    admits a common answer in every group it merges. -/
theorem branch_residual_outcome (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
      (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
      ∀ A, level m S A → H A ∨ ¬ H A
    let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let common := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A =>
      ∀ G, binary d R G → equal (Y F) (Y G) → finds m S (V G) → V G A
    let shared := fun d R m S V Y =>
      ∀ F, binary d R F → ∃ A, level m S A ∧ common d R m S V Y F A
    let together := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ U, level m S U ∧ ∀ G, binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → finds m S (V G) → V G U
    let after := fun d R m S V Y c =>
      ∃ Z, fits d R c Z ∧ visible d R Z ∧ together d R m S V Y Z
    let loss := fun t d R m S V Y j =>
      ∀ k u, rpow_at Q e o t k u →
        (after d R m S V Y u ↔ ¬ ro_less Q e o k j)
    let remaining := fun t d R m S V Y j =>
      rc_count Q e o j ∧ loss t d R m S V Y j
    let available := fun t d R Y => ∃ i b,
      rpow_at Q e o t i b ∧ fits d R b Y ∧ visible d R Y
    let offsets := fun t d R m S V Y Z i =>
      ∀ k c h a, rpow_at Q e o t k c → IntrinsicSum Q i k h → rpow_at Q e o t h a →
        after d R m S V Z c → after d R m S V Y a
    let replaces := fun t d R Y Z i =>
      ∀ j m, rpow_at Q e o t j m → ∀ S, SameViews Q S →
        ∀ V, legal d R m S V → offsets t d R m S V Y Z i
    let chain := fun (E : (((X → X → Prop) → Prop) → X → X → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → X → Prop) Y Z i =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → X → Prop,
        (∀ A B j, rc_count Q e o j → E A B j → P A B j) →
        (∀ A B C j k h, P A B j → P B C k → IntrinsicSum Q j k h → P A C h) →
          P Y Z i
    let reaches := fun t d R m S V Y E i =>
      ∃ Z, available t d R Z ∧ shared d R m S V Z ∧ chain E Y Z i
    let outcome := fun t d R m S V Y j =>
      remaining t d R m S V Y j ∧
      (∀ k, remaining t d R m S V Y k → SameRow Q j k) ∧
      (SameRow Q j o ↔ shared d R m S V Y) ∧
      ∀ i, rc_count Q e o i →
        (reaches t d R m S V Y (offsets t d R m S V) i ↔ ¬ ro_less Q e o i j) ∧
        (reaches t d R m S V Y (replaces t d R) i ↔ ¬ ro_less Q e o i j)
    ∀ t, IntrinsicSum Q e e t → ∀ d R m S V Y, available t d R Y →
      ∀ a, rpow_at Q e o t a m → SameViews Q S → legal d R m S V →
      ∀ j, remaining t d R m S V Y j → outcome t d R m S V Y j := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro fits visible common shared together after loss remaining available offsets
  intro replaces chain reaches outcome
  intro t two d R m S V Y start a power s ok j known
  have ht := an_sum_axis w am_unit am_unit two
  refine ⟨known,?_,?_,?_⟩
  · intro k other
    obtain ⟨b,_,first,_⟩ := rpow_total w ht known.1
    obtain ⟨c,_,second,_⟩ := rpow_total w ht other.1
    rcases ro_total w (rc_self w known.1) (rc_self w other.1) with eq|lt|gt
    · exact eq
    · have yes := (known.2 j b first).mpr (fun low => ro_strict w low am_refl)
      exact ((other.2 j b first).mp yes lt).elim
    have yes := (other.2 k c second).mpr (fun low => ro_strict w low am_refl)
    exact ((known.2 k c second).mp yes gt).elim
  · have z := ((known.2 o e (rpow_zero ht)).symm).trans
      (branch_span_zero w ee d R m S V Y)
    refine ⟨fun eq => z.mp (fun lt => ro_strict w lt (am_rev eq)),?_⟩
    intro pass
    rcases ro_total w (rc_self w known.1) (rc_self w (rc_null am_refl)) with eq|lt|gt
    · exact eq
    · exact ((branch_bounds w j known.1).1.2 lt).elim
    exact (z.mpr pass gt).elim
  intro i hi
  obtain ⟨b,_,size,_⟩ := rpow_total w ht hi
  have law := branch_residual_routes w ee back face sq miss turn t two d R m S V Y
    start a power s ok i b size
  exact ⟨law.1.trans (known.2 i b size),law.2.trans (known.2 i b size)⟩

#print axioms branch_residual_outcome
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
