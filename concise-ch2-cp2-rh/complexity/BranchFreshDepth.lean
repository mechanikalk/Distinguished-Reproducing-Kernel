import BranchFreshHistory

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

/-- Agreement with a question tree transfers its depth bounds.
    The same decoder works for every representative of the output,
    and agreement preserves separation from the all-off input. -/
theorem branch_fresh_depth (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let asks := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, SameRow Q j o → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    let off := fun _ : X → X → Prop => ¬ Q e e
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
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
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      IntrinsicSum Q d d m → ∀ R, SameViews Q R →
        ∀ h (W : ((X → X → Prop) → Prop) → X → X → Prop),
          (∃ V, asks d R h V ∧ ∀ F, binary d R F → equal (V F) (W F)) →
          (produces d m R W → ¬ ro_less Q e o h n ∧
            (separates d R W → ro_less Q e o n h)) ∧
          (checksAll d m R W → ¬ ro_less Q e o h d) := by
  intro equal move stage level stable binary asks off finds separates query target forbid avoids
  intro checksAll produces t n d m two power dd R r h W
  rintro ⟨V,path,same⟩
  have hd := (branch_power_cancel w two power).1
  have transfer (F : (X → X → Prop) → Prop) (f : binary d R F)
      (T : X → X → Prop) (eq : equal (V F) T) : equal (W F) T :=
    fun i j => (same F f i j).symm.trans (eq i j)
  constructor
  · rintro ⟨get,out⟩
    have pass : produces d m R V :=
      ⟨get,fun F f T eq => out F f T (transfer F f T eq)⟩
    have pick := (branch_lift_output w ee back face sq miss turn d m hd dd R r V).mp pass
    have low := branch_question_depth w ee face sq miss turn t n d two power R r h V path pick
    refine ⟨low.1,?_⟩
    intro sep
    have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun a => a ee)⟩
    refine low.2 ?_
    intro F f eq
    have init := transfer off zero _ eq
    exact sep F f (fun i j => (init i j).trans (same F f i j))
  rintro ⟨check,ok⟩
  have all : checksAll d m R V :=
    ⟨check,fun F f T eq => ok F f T (transfer F f T eq)⟩
  obtain ⟨b,_,count,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hd
  exact (branch_check_depth w ee back face sq miss turn t n d m b two power dd count R r h V path all).1

#print axioms branch_fresh_depth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
