import BranchScaleMeasure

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

/-- A further split advances the first measured count by
    the unit and doubles the second, for every representative. -/
theorem branch_scale_step (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let injects := fun (T : (X → X → Prop) → Prop) b =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        (∀ A, T A → level b Q (get A)) ∧
        ∀ A B, T A → T B → (equal (get A) (get B) ↔ equal A B)
    let lossless := fun d R b => ∃ Y, fits d R b Y ∧ reflects d R Y
    let width := fun t (test : X → Prop) r => rc_count Q e o r ∧
      ∀ h b, rpow_at Q e o t h b → (test b ↔ ¬ ro_less Q e o h r)
    let parentSize := fun t R n r =>
      ∃ d, rpow_at Q e o t n d ∧ width t (injects (level d R)) r
    let inputSize := fun t R n r =>
      ∃ d, rpow_at Q e o t n d ∧ width t (lossless d R) r
    ∀ t, IntrinsicSum Q e e t → ∀ n j, rc_count Q e o n → IntrinsicSum Q n e j →
      ∀ R, SameViews Q R → ∀ a b i l,
        parentSize t R n a → parentSize t R j b → inputSize t R n i → inputSize t R j l →
          IntrinsicSum Q a e b ∧ IntrinsicSum Q i i l := by
  intro equal move stage level stable binary sameOn fits reflects injects
  intro lossless width parentSize inputSize
  intro t two n j hn next R r a b i l before afterAt small large
  obtain ⟨d,_,power,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hn
  obtain ⟨k,m,step,dbl,more⟩ := branch_double_depth w t n d two power
  have kj := (an_group w).single step next
  have full := rpow_move w more am_refl kj am_refl
  have old := branch_scale_measure w ee t n d two power R r
  have later := branch_scale_measure w ee t j m two full R r
  have di := am_rev ((old i).2.mp small)
  exact ⟨(ag_rows w (am_rev ((old a).1.mp before)) am_refl
    (am_rev ((later b).1.mp afterAt))).mp next,
    (ag_rows w di di (am_rev ((later l).2.mp large))).mp dbl⟩

#print axioms branch_scale_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
