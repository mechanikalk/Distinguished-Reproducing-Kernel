import BranchWireTwo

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

/-- Agreement suffices for one decoder working on all names of all
    actual messages. Define each returned entry by compatibility. -/
theorem branch_wire_recover (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let decodes := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) (get : ((X → X → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∀ T, equal (Y F) T → equal (W F) (get T)
    ∀ d R Y W, derives d R Y W ↔ ∃ get, decodes d R Y W get := by
  intro equal move stage level stable binary derives decodes
  intro d R Y W
  constructor
  · intro law
    refine ⟨fun T i j => ∃ G, binary d R G ∧ equal (Y G) T ∧ W G i j,?_⟩
    intro F f T eq i j
    refine ⟨fun p => ⟨F,f,eq,p⟩,?_⟩
    rintro ⟨G,g,v,z⟩
    exact (law F G f g (fun x y => (eq x y).trans (v x y).symm) i j).mpr z
  rintro ⟨get,read⟩ F G f g same i j
  exact (read F f _ same i j).trans (read G g (Y G) (fun _ _ => Iff.rfl) i j).symm

#print axioms branch_wire_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
