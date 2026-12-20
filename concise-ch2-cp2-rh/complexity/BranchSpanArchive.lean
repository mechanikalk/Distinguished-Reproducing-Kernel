import BranchSpanInterfaces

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

/-- Index the input patterns by their distinct marks, then move
    them to the full level. This construction uses no record
    of a path or order of questions. -/
theorem branch_span_archive (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
    ∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
      ∀ R, SameViews Q R → ∃ Y, archive d R b Y := by
  intro equal move stage level stable binary sameOn fits reflects outputs archive
  intro t n d b two power count R r
  have hb := (branch_power_cancel w two count).1
  obtain ⟨W,_,all,read⟩ := branch_all_answers w ee t n d two power b count R r
  have num := branch_index_output w ee t d b two R W W all.1 all.2 (fun _ _ _ _ => Iff.rfl)
  have levelSize := branch_index_level w ee t d b two count Q (views_self Q)
  obtain ⟨get,onto,keep⟩ := branch_wire_recode w b b hb hb (branch_bounds w b hb).2.1.2
    _ _ num levelSize
  let Y := fun F => get (W F)
  have fit : fits d R b Y := by
    intro F f
    obtain ⟨U,u,eq⟩ := onto (W F) ⟨W F,⟨F,f,fun _ _ => Iff.rfl⟩,fun _ _ => Iff.rfl⟩
    exact branch_change Q e o b Q _ _ u (fun x y => (eq x y).symm)
  refine ⟨Y,fit,(branch_answer_capacity w ee t n d b two power count R r Y ?_).2 fit⟩
  intro F G f g eq
  exact (read F G f g).mp ((keep (W F) (W G)
    ⟨W F,⟨F,f,fun _ _ => Iff.rfl⟩,fun _ _ => Iff.rfl⟩
    ⟨W G,⟨G,g,fun _ _ => Iff.rfl⟩,fun _ _ => Iff.rfl⟩).mp eq)

#print axioms branch_span_archive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
