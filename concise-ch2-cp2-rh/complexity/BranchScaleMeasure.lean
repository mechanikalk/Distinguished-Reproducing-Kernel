import BranchScaleUnique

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

/-- Measure one parent and the full assignment of marks by
    the same least-depth test. The two resulting counts are depth and
    number of parents, independently of the choice of representatives. -/
theorem branch_scale_measure (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ r,
        (parentSize t R n r ↔ SameRow Q r n) ∧ (inputSize t R n r ↔ SameRow Q r d) := by
  intro equal move stage level stable binary sameOn fits reflects injects
  intro lossless width parentSize inputSize
  intro t n d two power R base r
  have parents (b : X) (size : rpow_at Q e o t n b) : width t (injects (level b R)) n :=
    ⟨rpow_count size,fun h a cap => branch_scale_encode w ee t n b h a two size cap _
      (branch_index_level w ee t n b two size R base)⟩
  have marks (b : X) (size : rpow_at Q e o t n b) : width t (lossless b R) b := by
    have hb := (branch_power_cancel w two size).1
    obtain ⟨z,_,count,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hb
    exact ⟨hb,fun h a cap =>
      (branch_scale_marks w ee t n b z two size count R base h a cap).2⟩
  constructor
  · refine ⟨?_,fun eq => ⟨d,power,(branch_scale_unique w t two _ _ (parents d power) r).mpr eq⟩⟩
    rintro ⟨b,size,cut⟩
    exact (branch_scale_unique w t two _ _ (parents b size) r).mp cut
  refine ⟨?_,fun eq => ⟨d,power,(branch_scale_unique w t two _ _ (marks d power) r).mpr eq⟩⟩
  rintro ⟨b,size,cut⟩
  exact am_trans ((branch_scale_unique w t two _ _ (marks b size) r).mp cut)
    (rpow_congr w size power am_refl am_refl)

#print axioms branch_scale_measure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
