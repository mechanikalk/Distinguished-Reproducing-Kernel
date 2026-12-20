import BranchSpanSelect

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

/-- Every orientation that separates the two children gives a
    reversible decomposition into the parent and one answer. The
    same orientation is used when reading and writing. -/
theorem branch_span_tag (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    ∀ name, tags name → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
      (∀ U, level c Q U → level b Q (ReadThrough Q U U) ∧
        (mark name U ∨ ¬ mark name U)) ∧
      ∀ A, level b Q A → ∀ p : Prop, (p ∨ ¬ p) →
        level c Q (name A p) ∧ ∀ U, level c Q U →
          (equal (name A p) U ↔ equal A (ReadThrough Q U U) ∧ (p ↔ mark name U)) := by
  intro equal move stage level root tags lastBit mark
  intro name tag b c hb twice
  have yes : Q e e ∨ ¬ Q e e := .inl ee
  have up (A : X → X → Prop) (a : SameViews Q A) := tag.1 A a _ yes
  have faith (A B : X → X → Prop) (a : SameViews Q A) (b : SameViews Q B) :
      equal (name A (Q e e)) (name B (Q e e)) ↔ equal A B := by
    have test := tag.2 A B a b _ _ yes yes
    exact ⟨fun eq => (test.mp eq).1,fun eq => test.mpr ⟨eq,Iff.rfl⟩⟩
  have read := branch_span_bit w ee back face sq miss (fun A => name A (Q e e)) ⟨up,faith⟩
    b c hb twice
  refine ⟨read.1,?_⟩
  intro A a p dec
  have av := branch_last Q e o b Q _ a
  have rootA := tag.1 A av p dec
  have live := (branch_root_level w b c hb twice Q _ _ rootA).mpr a
  have tagA := tag.2 A _ av
    (branch_last Q e o b Q _ (read.1 _ live).1) p _ dec yes
  have m : mark name (name A p) ↔ p :=
    ⟨fun h => (tagA.mp h).2.mpr ee,
      fun y => tagA.mpr ⟨fun i j => (rootA.2 i j).symm,fun _ => ee,fun _ => y⟩⟩
  refine ⟨live,?_⟩
  intro U u
  refine (read.2 _ _ live u).trans ?_
  exact ⟨fun r => ⟨fun i j => (rootA.2 i j).symm.trans (r.1 i j),m.symm.trans r.2⟩,
    fun r => ⟨fun i j => (rootA.2 i j).trans (r.1 i j),m.trans r.2⟩⟩

#print axioms branch_span_tag
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
