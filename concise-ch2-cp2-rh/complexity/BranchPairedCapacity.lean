import BranchProtectRecord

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

/-- An entire level of records cannot be used when the last paired
    table has to retain all answers. This bound precedes any choice
    of how to recover the lost distinction. -/
theorem branch_paired_capacity (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let retains := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → equal (W F) (W G) → sameOn d R F G
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    ∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
      ∀ R, SameViews Q R → ∀ h c, rpow_at Q e o t h c →
        ∀ W, fits d R c W → retains d R (across W) → ro_less Q e o d h := by
  intro equal move stage level stable binary sameOn retains fits opposite cross paired across
  let off := fun _ : X → X → Prop => ¬ Q e e
  intro t n d b two power count R r h c hc W bound after
  have keep : retains d R W := by
    intro F G f g eq
    have u := branch_last Q e o c Q _ (bound F f)
    have v := branch_last Q e o c Q _ (bound G g)
    have pair := ((branch_paired_reading w ee back face sq miss _ u).2.2.2 _ v).2.2
    exact after F G f g (pair.mpr (.inl eq))
  have min := (branch_answer_capacity w ee t n d b two power count R r W keep).1 h c hc bound
  rcases ro_total w (rc_self w (rpow_count count)) (rc_self w (rpow_count hc)) with eq|lt|gt
  · have bc := rpow_congr w count hc am_refl eq
    have exactFit : fits d R b W :=
      fun F f => (branch_level_move w b c bc Q _).mpr (bound F f)
    have loss := (branch_full_opposite w ee back face sq miss t n d b two power count R r
      W keep exactFit).2.2
    have z : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun a => a ee)⟩
    obtain ⟨G,g,apart,_,same⟩ := loss off z
    exact (apart (after off G z g same)).elim
  · exact lt
  exact (min gt).elim

#print axioms branch_paired_capacity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
