import BranchCheckDepth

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

/-- At minimum depth each record has an opposite giving a different
    answer on some proposed terminal. Pairing the two records loses
    that answer. Taking an oriented child first preserves them all. -/
theorem branch_check_record (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let conflict := fun d m R (F G : (X → X → Prop) → Prop) =>
      ∃ U, level m R U ∧
        ((avoids (forbid d R F) U ∧ ¬ avoids (forbid d R G) U) ∨
         (avoids (forbid d R G) U ∧ ¬ avoids (forbid d R F) U))
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let protects := fun d R b (W Z : ((X → X → Prop) → Prop) → X → X → Prop) =>
      fits d R b Z ∧ (∀ F, binary d R F → root (W F) (Z F) ∧ equal (cross (across Z F)) (W F)) ∧
        ∀ F G, binary d R F → binary d R G →
          (equal (across Z F) (across Z G) ↔ equal (W F) (W G))
    ∀ t n d m b c, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      IntrinsicSum Q d d m → rpow_at Q e o t d b → IntrinsicSum Q b b c →
      ∀ R, SameViews Q R →
        ∀ Y, fits d R b Y → checksAll d m R Y →
          reflects d R Y ∧ (∀ T, outputs d R Y T ↔ level b Q T) ∧
          ¬ checksAll d m R (across Y) ∧
          (¬ finds m R (avoids (forbid d R off)) ∧
            ∃ G, binary d R G ∧ finds m R (avoids (forbid d R G)) ∧
              equal (across Y off) (across Y G)) ∧
          (∀ F, binary d R F → ∃ G, binary d R G ∧ conflict d m R F G ∧
            equal (cross (Y F)) (Y G) ∧ equal (across Y F) (across Y G)) ∧
          ∃ Z, protects d R c Y Z ∧ checksAll d m R (across Z) := by
  intro equal move stage level stable binary sameOn fits reflects outputs query target forbid
  intro avoids checksAll finds off conflict root opposite cross paired across protects
  intro t n d m b c two power dd count bb R r Y bound check
  have ok := branch_common_check w ee back face sq miss turn d m (branch_power_cancel w two power).1 dd R r
  have keep := (ok Y).mp check
  obtain ⟨same,full,loss⟩ := branch_full_opposite w ee back face sq miss t n d b two power count
    R r Y keep bound
  obtain ⟨Z,up⟩ := branch_protect_record w ee back face sq miss turn b c
    (branch_power_cancel w two count).1 bb d R Y bound
  refine ⟨same,full,?_,?_,?_,Z,up,(ok _).mpr ?_⟩
  · intro after
    have lt := branch_paired_capacity w ee back face sq miss t n d b two power count R r
      d b count Y bound ((ok _).mp after)
    exact ro_strict w lt am_refl
  · have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun p => p ee)⟩
    have no : ¬ finds m R (avoids (forbid d R off)) := by
      intro hit
      have transfer := branch_exclusions w ee back face sq miss turn d m
        (branch_power_cancel w two power).1 dd R r off zero
      obtain ⟨_,_,bad⟩ := transfer.2.2.2.2.mp hit
      exact bad ee
    obtain ⟨G,g,apart,_,same⟩ := loss off zero
    have diff := branch_check_difference w ee back face sq miss turn t n d m two power dd R r
      off G zero g
    obtain ⟨U,u,yes⟩ := diff.mp apart
    refine ⟨no,G,g,⟨U,u,?_⟩,same⟩
    exact (yes.resolve_left (fun z => no ⟨U,u,z.1⟩)).1
  · intro F f
    obtain ⟨G,g,apart,opposite,hit⟩ := loss F f
    have diff := branch_check_difference w ee back face sq miss turn t n d m two power dd R r F G f g
    exact ⟨G,g,diff.mp apart,opposite,hit⟩
  exact fun F G f g eq => keep F G f g ((up.2.2 F G f g).mp eq)

#print axioms branch_check_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
