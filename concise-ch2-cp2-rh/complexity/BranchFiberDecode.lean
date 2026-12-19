import BranchFiberMember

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

/-- Choose a decoder respecting agreement even away from the actual
    records. This lets the same decoder act at unreached leaves. -/
theorem branch_fiber_decode (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let coherent := fun get : (X → X → Prop) → X → X → Prop =>
      ∀ A B, equal A B → equal (get A) (get B)
    let decodes := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) (get : ((X → X → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∀ T, equal (Y F) T → equal (W F) (get T)
    ∀ d R Y W, derives d R Y W ↔ ∃ get, coherent get ∧ decodes d R Y W get := by
  intro equal move stage level stable binary derives coherent decodes
  intro d R Y W
  constructor
  · intro send
    let get := fun T i j => ∃ G, binary d R G ∧ equal (Y G) T ∧ W G i j
    refine ⟨get,?_,?_⟩
    · intro A B eq i j
      constructor
      · rintro ⟨G,g,same,hit⟩
        exact ⟨G,g,fun x y => (same x y).trans (eq x y),hit⟩
      rintro ⟨G,g,same,hit⟩
      exact ⟨G,g,fun x y => (same x y).trans (eq x y).symm,hit⟩
    intro F f T eq i j
    refine ⟨fun hit => ⟨F,f,eq,hit⟩,?_⟩
    rintro ⟨G,g,v,z⟩
    exact (send F G f g (fun x y => (eq x y).trans (v x y).symm) i j).mpr z
  rintro ⟨get,_,law⟩
  exact (branch_wire_recover Q e o d R Y W).mpr ⟨get,law⟩

#print axioms branch_fiber_decode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
