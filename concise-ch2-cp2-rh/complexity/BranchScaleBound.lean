import BranchScaleCombine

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

/-- A fixed construction from the unit and the width of one
    parent has one displacement at all tested depths. It can use sums,
    products, smaller allowances and the outer family composition. -/
theorem branch_scale_bound (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let room := fun (B : X → X → Prop) i j =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧
        ¬ ro_less Q e o k i ∧ ¬ ro_less Q e o h j
    let oneBudget := fun (_ : X) k h => SameRow Q k e ∧ SameRow Q h e
    let combinedBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ IntrinsicSum Q i a k ∧ IntrinsicSum Q j b h
    let generated := fun (L : (X → X → X → Prop) → Prop) B =>
      ∀ P : (X → X → X → Prop) → Prop, P oneBudget → (∀ A, L A → P A) →
        (∀ A C, P A → P C → P (combinedBudget A C)) → P B
    let injects := fun (T : (X → X → Prop) → Prop) b =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        (∀ A, T A → level b Q (get A)) ∧
        ∀ A B, T A → T B → (equal (get A) (get B) ↔ equal A B)
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let width := fun t (test : X → Prop) r => rc_count Q e o r ∧
      ∀ h b, rpow_at Q e o t h b → (test b ↔ ¬ ro_less Q e o h r)
    let parentSize := fun t R n r =>
      ∃ d, rpow_at Q e o t n d ∧ width t (injects (level d R)) r
    let tower := fun t i n => ∃ x, rpow_at Q e o t i x ∧ rpow_at Q e o t x n
    let baseBudget := fun (size : X → X → Prop) n k h => size n k ∧ SameRow Q k h
    let productBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ am_mul Q e o i a k ∧ am_mul Q e o j b h
    let underBudget := fun (A C : X → X → X → Prop) =>
      ∀ n k h, rc_count Q e o n → rc_count Q e o k → rc_count Q e o h → C n k h → room (A n) k h
    let computed := fun size B => ∀ P : (X → X → X → Prop) → Prop,
      P oneBudget → P (baseBudget size) →
      (∀ A C, P A → P C → P (combinedBudget A C)) →
      (∀ A C, P A → P C → P (productBudget A C)) →
      (∀ A C, P A → underBudget A C → P C) → P B
    let bounded := fun t (B : X → X → X → Prop) r => rc_count Q e o r ∧
      ∀ i n j y, tower t i n → IntrinsicSum Q i r j → tower t j y →
        ∀ k h, rc_count Q e o k → rc_count Q e o h → B n k h → within y k ∧ within y h
    ∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
      ∀ B, generated (computed (parentSize t R)) B → ∃ r, bounded t B r := by
  intro equal move stage level room oneBudget combinedBudget generated injects within
  intro width parentSize tower baseBudget productBudget underBudget computed bounded
  intro t two R r B build
  let P := fun C => ∃ a, bounded t C a
  have seed := branch_scale_start w ee t two R r
  have join : ∀ A C, P A → P C → P (combinedBudget A C) := by
    rintro A C ⟨a,left⟩ ⟨b,right⟩
    obtain ⟨p,sum,_⟩ := branch_scale_combine w t A C a b two left right
    exact ⟨p,sum⟩
  refine build P ⟨o,seed.1⟩ ?_ join
  intro A make
  refine make P ⟨o,seed.1⟩ ⟨o,seed.2⟩ join ?_ ?_
  · rintro C E ⟨a,left⟩ ⟨b,right⟩
    obtain ⟨p,_,prod⟩ := branch_scale_combine w t C E a b two left right
    exact ⟨p,prod⟩
  rintro C E ⟨a,prev⟩ sub
  refine ⟨a,prev.1,?_⟩
  intro i n j y first add last k h hk hh ok
  obtain ⟨l,il,ln⟩ := first
  obtain ⟨b,c,hb,hc,bc,bk,ch⟩ := sub n k h (branch_power_cancel w two ln).1 hk hh ok
  have cap := prev.2 i n j y ⟨l,il,ln⟩ add last b c hb hc bc
  exact ⟨branch_scale_widen w k b y ⟨hk,bk⟩ hb cap.1.2,
    branch_scale_widen w h c y ⟨hh,ch⟩ hc cap.2.2⟩

#print axioms branch_scale_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
