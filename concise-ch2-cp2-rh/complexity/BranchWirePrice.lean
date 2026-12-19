import BranchWireSize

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

/-- A smallest attainable signal count gives an exact criterion
    separately on every carrier, including the empty carrier. -/
theorem branch_wire_price (w : rw_marked Q e o f M D P) :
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
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
    let sends := fun d R (S : ((X → X → Prop) → Prop)) W =>
      ∃ Y : (((X → X → Prop) → Prop) → X → X → Prop), (∀ F, binary d R F → represented S (Y F)) ∧
        derives d R Y W
    let fitsSize := fun d R k W => ∃ S, indexed k S ∧ sends d R S W
    let carried := fun d R S (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → represented S (Y F)
    let inherited := fun d R (P : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
      ∀ W Y, P W → derives d R Y W → P Y
    let minimum := fun d R a (P : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
      (∃ W, fitsSize d R a W ∧ P W) ∧
        ∀ k W, rc_count Q e o k → fitsSize d R k W → P W → ¬ ro_less Q e o k a
    let possibleOn := fun d R S (P : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
      ∃ Y, carried d R S Y ∧ P Y
    ∀ d R a, rc_count Q e o a → ∀ P, inherited d R P → minimum d R a P →
      ∀ k S, rc_count Q e o k → indexed k S →
        (possibleOn d R S P ↔ ¬ ro_less Q e o k a) := by
  intro equal move stage level stable binary indexed derives represented sends fitsSize carried
  intro inherited minimum possibleOn
  intro d R a ha P follow opt k S hk size
  obtain ⟨⟨W,room,ok⟩,need⟩ := opt
  constructor
  · rintro ⟨Y,inside,done⟩
    exact need k Y hk ⟨S,size,Y,inside,fun _ _ _ _ eq => eq⟩ done
  intro le
  obtain ⟨Y,inside,read⟩ := branch_wire_transfer w d R a k ha hk le W room S size
  exact ⟨Y,inside,follow W Y ok read⟩

#print axioms branch_wire_price
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
