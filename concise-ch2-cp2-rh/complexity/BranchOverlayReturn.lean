import BranchOverlay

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

/-- The whole-row comparison detects the absence of a witness for
    every reference and every probe. When there is a witness, no
    enlargement retaining these contacts has the supplied form. -/
theorem branch_overlay_return (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let covers := fun A B : X → X → Prop => ∀ i j, B i j → A i j
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let overlay := fun m R B (T : X → X → Prop) i j =>
      T i j ∨ level m R (target Q i j) ∧ avoids B (target Q i j)
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R B T, SameViews Q T →
        (named (overlay m R B T) ↔ ¬ finds m R (avoids B)) ∧
        (equal (overlay m R B T) T ↔ ¬ finds m R (avoids B)) ∧
        (∀ A, named A → covers A (overlay m R B T) → ¬ finds m R (avoids B)) ∧
        ∀ S, SameViews Q S → ∀ i j,
          (ReadThrough Q (overlay m R B T) S i j ↔
            ¬ finds m R (avoids B) ∧ ReadThrough Q T S i j) ∧
          (query S i j (overlay m R B T) ↔ ¬ finds m R (avoids B) ∧ query S i j T) := by
  intro equal move stage level finds blank named covers query target avoids overlay d m hd dd R B T t
  obtain ⟨ok,eq⟩ := branch_overlay_cells w ee back face sq miss m R B T t
  have empty := branch_overlay_agreement w ee back face sq miss turn d m hd dd R B T
  obtain ⟨_,_,_,force,collapse⟩ := branch_joined_views w ee _ ok
  have root := collapse T (.inl (fun _ _ => Iff.rfl))
  have need (A : X → X → Prop) (a : named A) (inc : covers A (overlay m R B T)) :
      ¬ finds m R (avoids B) :=
    empty.mp (force A a (fun i j h => inc i j ((eq i j).mpr h)))
  have same (no : ¬ finds m R (avoids B)) : equal (overlay m R B T) T :=
    fun i j => (eq i j).trans (root.mpr (empty.mpr no) i j)
  refine ⟨⟨fun h => need _ h (fun _ _ p => p),?_⟩,
    ⟨fun h => need T (.inl t) (fun i j => (h i j).mp),same⟩,need,?_⟩
  · exact fun no => .inl (views_congr t (fun i j => (same no i j).symm))
  intro S s i j
  obtain ⟨one,both⟩ := branch_joined_read w ee _ ok S s i j
  have refl : equal S S := fun _ _ => Iff.rfl
  have read (A : X → X → Prop) (h : equal (overlay m R B T) A) :
      query S i j (overlay m R B T) ↔ query S i j A :=
    branch_product_congr h (branch_product_congr (Q:=Q) refl h) i j
  constructor
  · constructor
    · intro p
      have no := empty.mp (one.mp ((branch_product_congr eq refl i j).mp p)).1
      exact ⟨no,(branch_product_congr (same no) refl i j).mp p⟩
    exact fun h => (branch_product_congr (same h.1) refl i j).mpr h.2
  constructor
  · intro p
    have no := empty.mp (both.mp ((read _ eq).mp p)).1
    exact ⟨no,(read _ (same no)).mp p⟩
  exact fun h => (read _ (same h.1)).mpr h.2

#print axioms branch_overlay_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
