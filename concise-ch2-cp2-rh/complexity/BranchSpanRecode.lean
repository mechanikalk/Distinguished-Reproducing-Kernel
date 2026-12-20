import BranchSpanParallel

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

/-- Carry a reading through a larger level without gaining or losing
    any distinction. Only the original indexing is needed. -/
theorem branch_span_recode (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    ∀ b c, rc_count Q e o b → rc_count Q e o c → ¬ ro_less Q e o c b →
      indexed b (level b Q) → indexed c (level c Q) →
      ∀ d R Y, fits d R b Y →
        ∃ Z, fits d R c Z ∧ derives d R Y Z ∧ derives d R Z Y := by
  intro equal move stage level stable binary indexed fits derives
  intro b c hb hc le ix iy d R Y fit
  obtain ⟨get,valid,law⟩ := branch_wire_recode w b c hb hc le _ _ ix iy
  have eq (F G : (X → X → Prop) → Prop) (f : binary d R F) (g : binary d R G) :=
    law (Y F) (Y G) ⟨_,fit F f,fun _ _ => Iff.rfl⟩ ⟨_,fit G g,fun _ _ => Iff.rfl⟩
  refine ⟨fun F => get (Y F),?_,fun F G f g => (eq F G f g).mpr,
    fun F G f g => (eq F G f g).mp⟩
  intro F f
  obtain ⟨V,v,same⟩ := valid (Y F) ⟨_,fit F f,fun _ _ => Iff.rfl⟩
  exact branch_change Q e o c Q _ _ v (fun i j => (same i j).symm)

#print axioms branch_span_recode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
