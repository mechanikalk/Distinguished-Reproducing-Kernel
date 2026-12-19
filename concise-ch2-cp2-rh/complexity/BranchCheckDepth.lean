import BranchPairedSection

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

/-- Even unrestricted definite questions require one binary step
    per parent if the result must answer every later check. At
    equality a record over the unit itself answers all the checks. -/
theorem branch_check_depth (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let asks := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, SameRow Q j o → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    let traces := fun d R m (Y W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → level m Q (Y F)) ∧
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (W F) (W G)
    ∀ t n d m b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      IntrinsicSum Q d d m → rpow_at Q e o t d b →
      ∀ R, SameViews Q R →
        ∀ h W, asks d R h W → checksAll d m R W →
          ¬ ro_less Q e o h d ∧
          (SameRow Q h d → ∃ Y, traces d R b Y W ∧ checksAll d m R Y) := by
  intro equal move stage level stable binary query target forbid avoids checksAll asks traces
  intro t n d m b two power dd count R r h W path check
  have ok := branch_common_check w ee back face sq miss turn d m (branch_power_cancel w two power).1 dd R r
  obtain ⟨c,hc,Y,bound,read⟩ := branch_history w ee face sq miss turn t two d R h W path
  have keep := (ok W).mp check
  have before := (ok Y).mpr (fun F G f g eq => keep F G f g (read F G f g eq))
  have cap := branch_answer_capacity w ee t n d b two power count R r Y ((ok Y).mp before)
  refine ⟨cap.1 h c hc bound,?_⟩
  intro eq
  have cb := rpow_congr w hc count am_refl eq
  exact ⟨Y,⟨fun F f => (branch_level_move w c b cb Q _).mp (bound F f),read⟩,before⟩

#print axioms branch_check_depth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
