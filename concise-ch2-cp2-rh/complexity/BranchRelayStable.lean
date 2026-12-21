import BranchRelaySilent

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

/-- Any nonblank represented input has a single positive contact
    sufficient to keep every stage, including every negative output, unchanged. -/
theorem branch_relay_stable (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let twinSteps := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i j A, rc_count Q e o i → IntrinsicSum Q i e j → P i A →
          P j (fun U => ReadThrough gate (A U) (A U))) → P h J
    ∀ A B, represents A B → SameViews Q A →
      ∃ y, B e y ∧ ∀ S T, represents S T → T e y →
        equal B T ∧ ∀ n J, twinSteps n J → equal (J B) (J T) := by
  intro equal blank root gate twin represents twinSteps
  intro A B rep live
  obtain ⟨y,_,hit⟩ := branch_relay_active w ee face turn A live
  refine ⟨y,((branch_relay_literal w ee face sq miss turn A B rep e y).2).mpr hit,?_⟩
  intro S T s p
  have same := ((branch_relay_cell w ee face sq miss turn A e y hit).2 S).mp ⟨T,s,p⟩
  have eq := (branch_relay_same w ee face sq miss turn A B S T rep s).mp same
  refine ⟨eq,?_⟩
  intro n J path
  refine path (fun _ D => equal (D B) (D T)) (fun _ _ => eq) ?_
  exact fun _ _ _ _ _ ih => branch_product_congr (Q:=gate) ih ih

#print axioms branch_relay_stable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
