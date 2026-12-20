import BranchSpanTag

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

/-- Append the last answer of the second reading to the joint
    reading. Splitting it off again recovers both components
    on every representative. -/
theorem branch_span_step (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
      (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
        (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
    let lastBit := fun (lift : ((X → X → Prop) → X → X → Prop)) (U : X → X → Prop) =>
      equal U (lift (ReadThrough Q U U))
    let mark := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
      lastBit (fun A => name A (Q e e))
    let square := fun A => ReadThrough Q A A
    let rectangle := fun b c a
        (pack : (X → X → Prop) → (X → X → Prop) → X → X → Prop)
        (left right : (X → X → Prop) → X → X → Prop) =>
      (∀ U V, level b Q U → level c Q V → level a Q (pack U V)) ∧
      (∀ W, level a Q W → level b Q (left W) ∧ level c Q (right W)) ∧
      ∀ U V W, level b Q U → level c Q V → level a Q W →
        (equal (pack U V) W ↔ equal U (left W) ∧ equal V (right W))
    ∀ name, tags name → ∀ b c a v z, rc_count Q e o c → IntrinsicSum Q c c v →
      rc_count Q e o a → IntrinsicSum Q a a z →
      ∀ pack left right, rectangle b c a pack left right →
        rectangle b v z (fun U V => name (pack U (square V)) (mark name V))
          (fun W => left (square W)) (fun W => name (right (square W)) (mark name W)) := by
  intro equal move stage level root tags lastBit mark square rectangle
  intro name tag b c a v z hc cv ha az pack left right prior
  have small := branch_span_tag w ee back face sq miss name tag c v hc cv
  have large := branch_span_tag w ee back face sq miss name tag a z ha az
  refine ⟨?_,?_,?_⟩
  · intro U V u x
    have read := small.1 V x
    exact (large.2 _ (prior.1 U _ u read.1) _ read.2).1
  · intro W y
    have read := large.1 W y
    have live := prior.2.1 _ read.1
    exact ⟨live.1,(small.2 _ live.2 _ read.2).1⟩
  intro U V W u x y
  have l := small.1 V x
  have r := large.1 W y
  have split := prior.2.2 U _ _ u l.1 r.1
  have writeV := (small.2 _ (prior.2.1 _ r.1).2 _ r.2).2 V x
  refine ((large.2 _ (prior.1 U _ u l.1) _ l.2).2 W y).trans ?_
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨ul,vr⟩ := split.mp p
    have eq := writeV.mpr ⟨fun i j => (vr i j).symm,q.symm⟩
    exact ⟨ul,fun i j => (eq i j).symm⟩
  rintro ⟨p,q⟩
  obtain ⟨vr,last⟩ := writeV.mp (fun i j => (q i j).symm)
  exact ⟨split.mpr ⟨p,fun i j => (vr i j).symm⟩,last.symm⟩

#print axioms branch_span_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
