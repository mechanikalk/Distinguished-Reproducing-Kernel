import BranchWireSelect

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

/-- Compare a return with the oriented child of its own square.
    The comparison gives a definite bit, unchanged by renaming.
    A negative answer recovers the crossed child. -/
theorem branch_wire_bit (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let lastBit := fun (lift : ((X → X → Prop) → X → X → Prop)) (U : X → X → Prop) =>
      equal U (lift (ReadThrough Q U U))
    ∀ lift, orients lift → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
      ∀ U, level c Q U → (lastBit lift U ∨ ¬ lastBit lift U) ∧
        (¬ lastBit lift U → equal U (cross (lift (ReadThrough Q U U)))) ∧
        ∀ V, level c Q V → equal U V → (lastBit lift U ↔ lastBit lift V) := by
  intro equal move stage level root orients opposite cross lastBit
  intro lift orient b c hb twice U u
  obtain ⟨view,parent⟩ := (branch_project w b c hb twice Q U).mp u
  have square := views_product w.1 view view
  have rt := orient.1 _ square
  have child := (branch_root_level w b c hb twice Q _ _ rt).mpr parent
  refine ⟨(branch_table_test w ee c Q U u).2 _ child,?_,?_⟩
  · intro no
    have cmp := (branch_paired_reading w ee back face sq miss _ rt.1).2.2.2 U view
    have alternatives := cmp.2.2.mp (cmp.2.1.mpr rt.2)
    have other := alternatives.resolve_left (fun h => no (fun i j => (h i j).symm))
    exact fun i j => (other i j).symm
  intro V v uv
  have live := branch_last Q e o c Q V v
  have eq := (orient.2 _ _ square (views_product w.1 live live)).mpr
    (branch_product_congr (Q:=Q) uv uv)
  exact ⟨fun h i j => (uv i j).symm.trans ((h i j).trans (eq i j)),
    fun h i j => (uv i j).trans ((h i j).trans (eq i j).symm)⟩

#print axioms branch_wire_bit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
