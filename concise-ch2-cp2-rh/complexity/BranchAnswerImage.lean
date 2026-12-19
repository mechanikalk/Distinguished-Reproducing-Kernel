import BranchFullSubset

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

/-- Retaining all the answers requires a full interval of outputs even
    after restricting the allowed representatives of each answer pattern.
    The comparison uses a relation because the original output may
    distinguish two inputs agreeing on all the parents. -/
theorem branch_answer_image (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ t n d b, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t d b →
      ∀ R, SameViews Q R → ∀ W, retains d R W →
        ∀ S : (X → X → Prop) → Prop,
          (∀ F, binary d R F → ∃ G, binary d R G ∧ sameOn d R F G ∧ S (W G)) →
          ∃ H, indexed b H ∧ ∀ T, H T → ∃ G, binary d R G ∧ S (W G) ∧ equal (W G) T := by
  intro equal move stage level stable binary sameOn retains indexed
  intro t n d b two power count R r W keep S enough
  obtain ⟨Z,_,fill,read⟩ := branch_all_answers w ee t n d two power b count R r
  have size := branch_index_output w ee t d b two R Z Z fill.1 fill.2 (fun _ _ _ _ => Iff.rfl)
  let images := fun A T => ∃ G, binary d R G ∧ equal (Z G) A ∧ S (W G) ∧ equal (W G) T
  have total (A : X → X → Prop) (a : ∃ F, binary d R F ∧ equal (Z F) A) :
      ∃ T, images A T := by
    obtain ⟨F,f,fa⟩ := a
    obtain ⟨G,g,fg,s⟩ := enough F f
    have eq := (read F G f g).mpr fg
    exact ⟨W G,G,g,fun i j => (eq i j).symm.trans (fa i j),s,fun _ _ => Iff.rfl⟩
  have faithful (A B U V : X → X → Prop) (u : images A U) (v : images B V)
      (uv : equal U V) : equal A B := by
    obtain ⟨F,f,fa,_,fu⟩ := u
    obtain ⟨G,g,gb,_,gv⟩ := v
    have same := keep F G f g (fun i j => (fu i j).trans ((uv i j).trans (gv i j).symm))
    have eq := (read F G f g).mpr same
    exact fun i j => (fa i j).symm.trans ((eq i j).trans (gb i j))
  obtain ⟨H,h,sub⟩ := branch_image_relation w b (branch_power_cancel w two count).1 _ size
    images total (fun A B U V _ _ => faithful A B U V)
  refine ⟨H,h,?_⟩
  intro T t
  obtain ⟨_,_,_,⟨G,g,_,s,gu⟩,ut⟩ := sub T t
  exact ⟨G,g,s,fun i j => (gu i j).trans (ut i j)⟩

#print axioms branch_answer_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
