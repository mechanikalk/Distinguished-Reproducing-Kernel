import BranchSlotReturn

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

/-- At a doubled level each table determines its parent and one
    definite orientation bit. Agreement of those two readings is
    equivalent to agreement of the tables. -/
theorem branch_span_bit (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let lastBit := fun (lift : ((X → X → Prop) → X → X → Prop)) (U : X → X → Prop) =>
      equal U (lift (ReadThrough Q U U))
    ∀ lift, orients lift → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
      (∀ U, level c Q U → level b Q (ReadThrough Q U U) ∧
        (lastBit lift U ∨ ¬ lastBit lift U)) ∧
      ∀ U V, level c Q U → level c Q V →
        (equal U V ↔ equal (ReadThrough Q U U) (ReadThrough Q V V) ∧
          (lastBit lift U ↔ lastBit lift V)) := by
  intro equal move stage level root orients lastBit lift up b c hb twice
  have test := branch_wire_bit w ee back face sq miss lift up b c hb twice
  have parent (U : X → X → Prop) (u : level c Q U) : level b Q (ReadThrough Q U U) :=
    ((branch_project w b c hb twice Q U).mp u).2
  refine ⟨fun U u => ⟨parent U u,(test U u).1⟩,?_⟩
  intro U V u v
  have left := test U u
  have right := test V v
  refine ⟨fun eq => ⟨branch_product_congr (Q:=Q) eq eq,left.2.2 V v eq⟩,?_⟩
  rintro ⟨pair,bit⟩
  have p := branch_last Q e o b Q _ (parent U u)
  have q := branch_last Q e o b Q _ (parent V v)
  have same := (up.2 _ _ p q).mpr pair
  rcases left.1 with yes|no
  · have other := bit.mp yes
    exact fun x y => (yes x y).trans ((same x y).trans (other x y).symm)
  have l := left.2.1 no
  have r := right.2.1 (fun y => no (bit.mpr y))
  have read := branch_paired_reading w ee back face sq miss _ (up.1 _ p).1
  have eq := ((read.2.2.2 _ (up.1 _ q).1).1).mpr same
  exact fun x y => (l x y).trans ((eq x y).trans (r x y).symm)

#print axioms branch_span_bit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
