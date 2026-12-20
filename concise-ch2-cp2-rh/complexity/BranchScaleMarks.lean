import BranchScaleProduct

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

/-- Preserving the independently variable marks has exactly
    the same capacity test as naming an element of the full archive
    level, even when the encoding of those marks can vary. -/
theorem branch_scale_marks (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    ∀ t n d z, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d z →
      ∀ R, SameViews Q R → ∀ h b, rpow_at Q e o t h b →
        (lossless d R b ↔ injects (level z Q) b) ∧
        (lossless d R b ↔ ¬ ro_less Q e o h d) := by
  intro equal move stage level stable binary sameOn fits reflects injects
  intro lossless
  intro t n d z two power count R r h b size
  have idx := branch_index_level w ee t d z two count Q (views_self Q)
  have eq := branch_scale_encode w ee t d z h b two count size _ idx
  have cut : lossless d R b ↔ injects (level z Q) b := by
    constructor
    · rintro ⟨Y,fit,read⟩
      exact eq.mpr ((branch_answer_capacity w ee t n d z two power count R r Y
        (fun F G f g => (read F G f g).mp)).1 h b size fit)
    rintro ⟨get,put,keep⟩
    obtain ⟨Y,fit,read,_⟩ := branch_span_archive w ee t n d z two power count R r
    exact ⟨fun F => get (Y F),fun F f => put _ (fit F f),
      fun F G f g => (keep _ _ (fit F f) (fit G g)).trans (read F G f g)⟩
  exact ⟨cut,cut.trans eq⟩

#print axioms branch_scale_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
